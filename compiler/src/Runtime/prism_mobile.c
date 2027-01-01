/* Same-architecture closure delivery. Only compiler-approved entries in the
 * receiving program's table can be dispatched. The checksum detects damage,
 * not sender identity. Transport must restrict delivery to trusted peers. */
#include "prism_array.h"
#include "prism_buffer.h"
#include "prism_int.h"
#include "prism_mem.h"
#include "prism_string.h"
#if !defined(__wasm__)
#include <unistd.h>
#if defined(__APPLE__) || defined(__linux__)
#include <sys/random.h>
#endif
#endif

enum { MALFORMED = 2, FOREIGN = 3, UNSUPPORTED = 4, UNCERTIFIED = 5 };
enum { HEX_LEN = 64, WORD = 8 };
_Static_assert(sizeof(long) == WORD, "mobility requires the Prism word ABI");
#if defined(__aarch64__)
#define CPU 1
#elif defined(__x86_64__)
#define CPU 2
#elif defined(__riscv) && __riscv_xlen == 64
#define CPU 3
#else
#define CPU 0
#endif

/* Pointers never cross the wire. Native words are copied at potentially
 * unaligned offsets. The schema from the receiver determines every read. */
static const unsigned char magic[] = {'P', 'R', 'M', 'O', 'V', 'E', 2, 0};
enum { HEADER = sizeof(magic) + 2 + 2 * HEX_LEN + 3 * WORD };

/* Preserve the nonzero wire word. Independent senders (including forked
 * children) start at independent offsets, then advance without repeats. */
static uint64_t next_serial(void) {
#if CPU
    static pid_t sender;
    static uint64_t serial;
    pid_t pid = getpid();
    if (pid != sender) {
        uint64_t initial;
        if (getentropy(&initial, sizeof initial)) return 0;
        serial = initial;
        sender = pid;
    }
    return serial == UINT64_MAX ? 0 : ++serial;
#else
    return 0;
#endif
}

static long refuse(long code) {
    long reason = prism_int_of_long(code);
    return prism_ctor(1, 1, &reason);
}

static long success(long value) {
    return prism_ctor(0, 1, &value);
}

static void digest(const void *bytes, long n, unsigned char *out) {
    long hex = prism_blake3_bytes(bytes, n);
    memcpy(out, prism_str_data(hex), HEX_LEN);
    prism_rc_dec(hex);
}

static void put(unsigned char **p, uint64_t value) {
    memcpy(*p, &value, WORD);
    *p += WORD;
}

static uint64_t take(const unsigned char **p) {
    uint64_t value;
    memcpy(&value, *p, WORD);
    *p += WORD;
    return value;
}

/* Only compiler-generated schema strings are parsed here. A product is
 * (fields), a sum is (fields|fields|...), an empty arm has no fields.
 * Skip unselected alternatives without consulting the incoming bytes. */
static const char *next_field(const char *s) {
    if (*s != '(') return s + 1;
    size_t nesting = 1;
    while (nesting) {
        s++;
        if (*s == '(') nesting++;
        if (*s == ')') nesting--;
    }
    return s + 1;
}

static const char *field_end(const char *s, long *arity) {
    *arity = 0;
    while (*s != ')' && *s != '|' && *s != ';') {
        (*arity)++;
        s = next_field(s);
    }
    return s;
}

static const char *variant(const char *s, uint64_t tag, long *arity) {
    s++;
    while (tag) {
        const char *end = field_end(s, arity);
        if (*end != '|') return NULL;
        s = end + 1;
        tag--;
    }
    field_end(s, arity);
    return s;
}

/* Reject a whole layout if even one arm contains an unsupported field.
 * An ordinary closure has a dash in place of its capture layout. */
static const char *schema(long table, uint64_t tag, uint64_t count) {
    const char *row = prism_str_data(table);
    const char *end = row + prism_str_len_bytes(table);
    while (row < end && tag) {
        const char *stop = memchr(row, ';', (size_t)(end - row));
        if (!stop) return NULL;
        if (--tag == 0) {
            long n;
            if (*row == '-' || memchr(row, '?', (size_t)(stop - row))) return NULL;
            return field_end(row, &n) == stop && (uint64_t)n == count ? row : NULL;
        }
        row = stop + 1;
    }
    return NULL;
}

static int immediate(char kind, uint64_t x) {
    switch (kind) {
    case 'i': return (x & 1) != 0;
    case 'u': return x == 0;
    case 'b': return x == 1 || x == 3;
    case 'c': {
        uint64_t c = x >> 1;
        return (x & 1) && c <= 0x10ffff && (c < 0xd800 || c > 0xdfff);
    }
    default: return 0;
    }
}

/* Measure first, then write. Every value has a leading word: a tagged
 * immediate, opaque bits, a byte length, a limb header or a variant tag. */
static long fields(const long *cell, const char *kinds, unsigned char *out) {
    long size = 0;
    for (long i = 0; i < cell[PRISM_ARITY_W]; i++, kinds = next_field(kinds)) {
        long x = cell[PRISM_HDR_WORDS + i];
        char k = *kinds;
        long n = 0;
        uint64_t word = (uint64_t)x;
        const void *bytes = NULL;
        if (__builtin_add_overflow(size, WORD, &size)) return -1;
        if (!immediate(k, word)) {
            if (!x || (x & 1)) return -1;
            const long *p = (const long *)x;
            long tag = p[PRISM_TAG_W], arity = p[PRISM_ARITY_W];
            if (k == '(') {
                long expected;
                const char *arm = variant(kinds, tag, &expected);
                if (!arm || arity != expected) return -1;
                word = tag;
                n = fields(p, arm, out ? out + WORD : NULL);
                if (n < 0) return -1;
            } else if (k == 's' && prism_tag_is_str(tag)) {
                word = n = prism_str_len_bytes(x);
                bytes = prism_str_data(x);
            } else if (k == 'y' && tag == PRISM_BUF_TAG) {
                word = n = prism_buf_len(x);
                bytes = prism_buf_ptr(x);
            } else if (k == 'i' && tag == PRISM_BIG_TAG) {
                /* Odd words are immediates. Even words carry limb count
                 * in bits 2..63 and sign in bit 1. */
                uint64_t limbs = arity < 0 ? 0 - (uint64_t)arity : (uint64_t)arity;
                if (!limbs || __builtin_mul_overflow(limbs, WORD, &n)) return -1;
                word = (limbs << 2) | (arity < 0 ? 2u : 0u);
                bytes = p + PRISM_HDR_WORDS;
            } else if ((k == 'f' || k == 'l' || k == 'q') && tag == 0 && arity == 0) {
                word = (uint64_t)prism_unbox(x);
            } else return -1;
        }
        if (__builtin_add_overflow(size, n, &size)) return -1;
        if (out) {
            put(&out, word);
            if (bytes && n) memcpy(out, bytes, (size_t)n);
            out += n;
        }
    }
    return size;
}

long prism_mobile_seal(long table, long bundle, long work) {
    const long *cell = (long *)work;
    long count = cell[PRISM_ARITY_W], tag = cell[PRISM_TAG_W];
    const char *kinds = schema(table, tag, count);
    if (!CPU || !kinds || prism_str_len_bytes(bundle) != HEX_LEN)
        return refuse(UNSUPPORTED);
    long size = fields(cell, kinds, NULL);
    if (size < 0 || __builtin_add_overflow(size, HEADER + HEX_LEN, &size))
        return refuse(UNSUPPORTED);
    uint64_t serial = next_serial();
    if (!serial) return refuse(UNSUPPORTED);
    long envelope = prism_buf_new(size, 0);
    unsigned char *base = (unsigned char *)prism_buf_ptr(envelope);
    unsigned char *p = base;
    memcpy(p, magic, sizeof(magic));
    p += sizeof(magic);
    *p++ = CPU;
    *p++ = 1; /* checked portable closure */
    memcpy(p, prism_str_data(bundle), HEX_LEN);
    p += HEX_LEN;
    digest(prism_str_data(table), prism_str_len_bytes(table), p);
    p += HEX_LEN;
    put(&p, serial);
    put(&p, tag);
    put(&p, count);
    fields(cell, kinds, p);
    digest(base, size - HEX_LEN, base + size - HEX_LEN);
    return success(envelope);
}

/* Walk the same immutable bytes twice. With a null destination, validate
 * the complete structure without allocating any cells. In the second pass
 * each newly owned child goes directly into its parent's slot. */
static int decode(const unsigned char **cursor, const unsigned char *end,
                  const char *kinds, long count, long *dest) {
    const unsigned char *p = *cursor;
    for (long i = 0; i < count; i++, kinds = next_field(kinds)) {
        if (end - p < WORD) return 0;
        uint64_t x = take(&p);
        char k = *kinds;
        long value = (long)x;
        if (k == '(') {
            long arity;
            const char *arm = variant(kinds, x, &arity);
            if (!arm) return 0;
            long *slots = NULL;
            if (dest) {
                long *cell = prism_alloc(arity);
                cell[PRISM_TAG_W] = (long)x;
                value = (long)cell;
                slots = cell + PRISM_HDR_WORDS;
            }
            if (!decode(&p, end, arm, arity, slots)) return 0;
        } else if (k == 's' || k == 'y') {
            if (x > (uint64_t)(end - p)) return 0;
            if (k == 's' && !prism_utf8_valid(p, (long)x)) return 0;
            if (dest) {
                if (k == 's') value = prism_str_lit((const char *)p, (long)x);
                else {
                    value = prism_buf_new((long)x, 0);
                    memcpy((void *)prism_buf_ptr(value), p, (size_t)x);
                }
            }
            p += x;
        } else if (k == 'i' && !(x & 1)) {
            uint64_t limbs = x >> 2;
            int negative = (x & 2) != 0;
            if (!limbs || limbs > (uint64_t)(end - p) / WORD) return 0;
            size_t n = (size_t)limbs * WORD;
            uint64_t high;
            memcpy(&high, p + n - WORD, WORD);
            /* Require canonical Int representation, including -2^62. */
            uint64_t limit = (UINT64_C(1) << 62) - (negative ? 0 : 1);
            if (!high || (limbs == 1 && high <= limit)) return 0;
            if (dest) {
                long *cell = prism_alloc((long)limbs);
                cell[PRISM_TAG_W] = PRISM_BIG_TAG;
                cell[PRISM_ARITY_W] = negative ? -(long)limbs : (long)limbs;
                memcpy(cell + PRISM_HDR_WORDS, p, n);
                value = (long)cell;
            }
            p += n;
        } else if (k == 'f' || k == 'l' || k == 'q') {
            if (dest) value = prism_box((long)x);
        } else if (!immediate(k, x)) return 0;
        if (dest) dest[i] = value;
    }
    *cursor = p;
    return 1;
}

/* Remember consumed envelopes, never the original closure or its captures.
 * An identical copy cannot be landed twice in this process. */
typedef struct Delivery {
    unsigned char hash[HEX_LEN];
    struct Delivery *next;
} Delivery;
static Delivery *spent[256];

static int claim(const unsigned char *hash) {
    unsigned bucket = (hash[0] * 31u + hash[1]) % 256;
    for (Delivery *d = spent[bucket]; d; d = d->next)
        if (!memcmp(hash, d->hash, HEX_LEN)) return 0;
    Delivery *d = malloc(sizeof(*d));
    if (!d) abort();
    memcpy(d->hash, hash, HEX_LEN);
    d->next = spent[bucket];
    spent[bucket] = d;
    return 1;
}

__attribute__((destructor)) static void clear_deliveries(void) {
    for (unsigned i = 0; i < 256; i++) {
        while (spent[i]) {
            Delivery *d = spent[i];
            spent[i] = d->next;
            free(d);
        }
    }
}

long prism_mobile_decode(long table, long bundle, long envelope) {
    long size = prism_buf_len(envelope);
    const unsigned char *p = prism_buf_ptr(envelope);
    if (size < HEADER + HEX_LEN || memcmp(p, magic, sizeof(magic)))
        return refuse(MALFORMED);
    const unsigned char *end = p + size - HEX_LEN;
    unsigned char hash[HEX_LEN];
    digest(p, size - HEX_LEN, hash);
    if (memcmp(hash, end, HEX_LEN)) return refuse(MALFORMED);
    p += sizeof(magic);
    if (!CPU || *p++ != CPU) return refuse(FOREIGN);
    if (*p++ != 1) return refuse(UNCERTIFIED);
    if (prism_str_len_bytes(bundle) != HEX_LEN ||
        memcmp(p, prism_str_data(bundle), HEX_LEN)) return refuse(FOREIGN);
    p += HEX_LEN;
    digest(prism_str_data(table), prism_str_len_bytes(table), hash);
    if (memcmp(hash, p, HEX_LEN)) return refuse(FOREIGN);
    p += HEX_LEN;
    if (!take(&p)) return refuse(MALFORMED);
    uint64_t tag = take(&p), count = take(&p);
    const char *kinds = schema(table, tag, count);
    if (!kinds) return refuse(UNCERTIFIED);
    const unsigned char *probe = p;
    if (!decode(&probe, end, kinds, (long)count, NULL) || probe != end)
        return refuse(MALFORMED);
    if (!claim(end)) return refuse(UNCERTIFIED);
    long *cell = prism_alloc_closure((long)count);
    cell[PRISM_TAG_W] = (long)tag;
    if (!decode(&p, end, kinds, (long)count, cell + PRISM_HDR_WORDS)) abort();
    return success((long)cell);
}
