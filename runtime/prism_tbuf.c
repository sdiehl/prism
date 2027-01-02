/* Unboxed typed buffers: raw 8-byte words with the rc==1 in-place discipline,
 * copied from prism_array_set/prism_buf_set. See prism_tbuf.h. */
#include "prism_tbuf.h"
#include "prism_mem.h"
#include "prism_io.h"
#include "prism_simd.h"

/* The length word sits first in the payload; the element words follow it. */
#define PRISM_TBUF_LEN_W (PRISM_HDR_WORDS)
#define PRISM_TBUF_ELEM0 (PRISM_HDR_WORDS + 1)

_Noreturn void prism_tbuf_oob(void) {
    fprintf(stderr, "fatal: " PRISM_BUFFER_INDEX_ERROR "\n");
    prism_runtime_trap();
}

static long tbuf_len(long *p) {
    return p[PRISM_TBUF_LEN_W];
}
static void tbuf_setlen(long *p, long l) {
    p[PRISM_TBUF_LEN_W] = l;
}
static long *tbuf_data(long *p) {
    return p + PRISM_TBUF_ELEM0;
}

/* Allocate a buffer of `n` raw element words with length n: the word count is the
   length word plus n element words. Checked non-negative and against overflow. */
static long *tbuf_alloc(long n) {
    if (n < 0) prism_tbuf_oob();
    size_t words;
    if (__builtin_add_overflow((size_t)n, (size_t)1, &words)) abort();
    long *p = prism_alloc((long)words);
    p[PRISM_TAG_W] = PRISM_TBUF_TAG;
    tbuf_setlen(p, n);
    return p;
}

static long tbuf_fill(long *p, long n, long init) {
    for (long i = 0; i < n; i++) tbuf_data(p)[i] = init;
    return (long)p;
}

long prism_tbuf_new(long n, long init) {
    return tbuf_fill(tbuf_alloc(n), n, init);
}

long prism_tbuf_scratch(long n, long init) {
    if (n < 0) prism_tbuf_oob();
    long *p = prism_scratch_words(prism_ckd_ladd(n, 1));
    if (!p) return prism_tbuf_new(n, init);
    tbuf_setlen(p, n);
    return tbuf_fill(p, n, init);
}

long prism_tbuf_len(long b) {
    return tbuf_len((long *)b); /* raw count; the call site retags it */
}

long prism_tbuf_get(long b, long i) {
    long *p = (long *)b;
    if (i < 0 || i >= tbuf_len(p)) prism_tbuf_oob();
    /* The raw word is boxed into an ordinary Int/Float cell; the borrowed buffer
       is dropped by the caller, so the returned element carries its own ref. */
    return prism_box(tbuf_data(p)[i]);
}

static double tbuf_float(long *data, long i) {
    double x;
    memcpy(&x, data + i, sizeof x);
    return x;
}

static long tbuf_bits(double x) {
    long bits;
    memcpy(&bits, &x, sizeof bits);
    return bits;
}

/* Both scans start at positive zero and round every addition in order. */
static double tbuf_scan(long b, long *prefix) {
    long *src = tbuf_data((long *)b);
    double sum = 0.0;
    for (long i = 0; i < prism_tbuf_len(b); ++i) {
        sum += tbuf_float(src, i);
        if (prefix) prefix[i] = tbuf_bits(sum);
    }
    return sum;
}

/* Positive IEEE doubles sort as unsigned integers. A NaN difference
   signals non-convergence just like infinity. Empty buffers give zero. */
long prism_tbuf_max_abs_diff(long a, long b) {
    long n = prism_tbuf_len(a);
    if (n != prism_tbuf_len(b)) prism_tbuf_oob();
    long *x = tbuf_data((long *)a), *y = tbuf_data((long *)b);
    unsigned long peak = 0;
    for (long i = 0; i < n; ++i) {
        unsigned long bits = (unsigned long)tbuf_bits(__builtin_fabs(tbuf_float(x, i) - tbuf_float(y, i)));
        if (bits > peak) peak = bits;
    }
    const unsigned long inf = (unsigned long)tbuf_bits(__builtin_inf());
    return prism_box((long)(peak > inf ? inf : peak));
}

long prism_tbuf_sum(long b) {
    return prism_box(tbuf_bits(tbuf_scan(b, NULL)));
}

long prism_tbuf_prefix_sum(long b) {
    long *out = tbuf_alloc(prism_tbuf_len(b));
    tbuf_scan(b, tbuf_data(out));
    return (long)out;
}

/* Check the last offset once, before any reads. The runtime is built with
   contraction disabled. Preserve both intermediate roundings and sum order. */
long prism_tbuf_sum_mul_add(long a, long b, long c, long base, long step, long n) {
    /* Keep the Int tags until here. A heap integer is outside the index
       domain and its address must never be interpreted as a stride. */
    if (!(base & step & n & 1L)) prism_tbuf_oob();
    base >>= 1;
    step >>= 1;
    n >>= 1;
    long last;
    if (base < 0 || step <= 0 || n < 0) prism_tbuf_oob();
    if (n && (__builtin_mul_overflow(n - 1, step, &last) ||
              __builtin_add_overflow(last, base, &last) ||
              last >= prism_tbuf_len(a) || last >= prism_tbuf_len(b) ||
              last >= prism_tbuf_len(c))) prism_tbuf_oob();

    long *x = tbuf_data((long *)a), *y = tbuf_data((long *)b), *z = tbuf_data((long *)c);
    double sum = 0.0;
    for (long i = 0; i < n; i++) {
        long p = base + i * step;
        sum += tbuf_float(x, p) * tbuf_float(y, p) + tbuf_float(z, p);
    }
    return prism_box(tbuf_bits(sum));
}

/* Check the complete range before borrowing, copying or writing. */
static void tbuf_range(long *p, long offset, long count) {
    long len = tbuf_len(p);
    if (offset < 0 || count < 0 || offset > len || count > len - offset) prism_tbuf_oob();
}

static long tbuf_write(long b, long i, const long *src, long count) {
    long *p = (long *)b;
    tbuf_range(p, i, count);
    long len = tbuf_len(p);
    long *q = p;
    if (p[PRISM_RC_W] == 1) {
        prism_rc_inc(b); /* survive the caller's drop of the borrowed arg */
    } else {
        q = tbuf_alloc(len);
        memcpy(tbuf_data(q), tbuf_data(p), (size_t)len * sizeof(long));
    }
    memmove(tbuf_data(q) + i, src, (size_t)count * sizeof(long));
    return (long)q;
}

long prism_tbuf_set(long b, long i, long x) {
    return tbuf_write(b, i, &x, 1);
}

/* Borrowed until the caller drops b. Only word alignment is required. */
long prism_tbuf_read_pair(long b, long i) {
    long *p = (long *)b;
    tbuf_range(p, i, PRISM_SIMD_WORDS);
    return (long)(tbuf_data(p) + i);
}

long prism_tbuf_write_pair(long b, long i, long lo, long hi) {
    const long words[PRISM_SIMD_WORDS] = {lo, hi};
    return tbuf_write(b, i, words, PRISM_SIMD_WORDS);
}

long prism_tbuf_load2(long b, long i) {
    const long *words = (const long *)prism_tbuf_read_pair(b, i);
    return prism_simd_vec(words[0], words[1]);
}

long prism_tbuf_store2(long b, long i, long v) {
    return prism_tbuf_write_pair(b, i, prism_simd_word(v, 0), prism_simd_word(v, 1));
}

/* A buffer equal to `dst` but with `dst[dstart..dstart+n)` overwritten by
   `src[sstart..sstart+n)`. Written in place when dst is uniquely owned, else onto
   a fresh copy. Both ranges are bounds-checked without overflowing. `src` is only
   read; overlapping ranges within one buffer are handled (memmove). */
long prism_tbuf_blit(long dst, long dstart, long src, long sstart, long n) {
    long *s = (long *)src;
    tbuf_range(s, sstart, n);
    return tbuf_write(dst, dstart, tbuf_data(s) + sstart, n);
}

/* Walk adjacent columns together. Each lane sums increasing p with
   contraction disabled, including the initial addition to positive zero. */
long prism_tbuf_matmul(long a, long b, long m, long k, long n) {
    if (!(m & k & n & 1L)) prism_tbuf_oob();
    m >>= 1;
    k >>= 1;
    n >>= 1;
    long mk, kn, mn;
    if (m < 0 || k < 0 || n < 0 ||
        __builtin_mul_overflow(m, k, &mk) || mk != prism_tbuf_len(a) ||
        __builtin_mul_overflow(k, n, &kn) || kn != prism_tbuf_len(b) ||
        __builtin_mul_overflow(m, n, &mn) ||
        (size_t)mn > PTRDIFF_MAX / sizeof(long) - PRISM_TBUF_ELEM0)
        prism_tbuf_oob();
    long result = prism_tbuf_new(mn, 0);
    if (!mn || !k) return result;
    long *x = tbuf_data((long *)a), *y = tbuf_data((long *)b);
    long *restrict out = tbuf_data((long *)result);
    for (long i = 0; i < m; ++i) {
        for (long p = 0; p < k; ++p) {
            double factor = tbuf_float(x, i * k + p);
            for (long j = 0; j < n; ++j) {
                double next = tbuf_float(out, i * n + j) + factor * tbuf_float(y, p * n + j);
                out[i * n + j] = tbuf_bits(next);
            }
        }
    }
    return result;
}
