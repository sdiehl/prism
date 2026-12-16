/* Unboxed typed buffers: raw 8-byte words with the rc==1 in-place discipline,
 * copied from prism_array_set/prism_buf_set. See prism_tbuf.h. */
#include "prism_tbuf.h"
#include "prism_mem.h"
#include "prism_simd.h"

/* The length word sits first in the payload; the element words follow it. */
#define PRISM_TBUF_LEN_W (PRISM_HDR_WORDS)
#define PRISM_TBUF_ELEM0 (PRISM_HDR_WORDS + 1)

_Noreturn void prism_tbuf_oob(void) {
    fprintf(stderr, "fatal: " PRISM_BUFFER_INDEX_ERROR "\n");
    exit(1);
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

long prism_tbuf_new(long n, long init) {
    long *p = tbuf_alloc(n);
    for (long i = 0; i < n; i++) tbuf_data(p)[i] = init;
    return (long)p;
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
