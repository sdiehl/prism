/* A small C library over the host imports. The whole program runs on one
 * thread, and there is no file system. */
#include "libc.h"

enum { PAGE = 65536, KEEP = 32 };
enum { STDIN, STDOUT, STDERR, ENTROPY };

int errno;
const char prism_native_kont_table[] = "";
const char prism_native_kont_state_map[] = "";

/* Exit runs the registered handlers, newest first, and flushes stdout. */
static struct {
    void (*run)(void *);
    void *arg;
} handlers[KEEP];
static int registered;

int __cxa_atexit(void (*run)(void *), void *arg, void *unit) {
    (void)unit;
    if (registered == KEEP) abort();
    handlers[registered].run = run;
    handlers[registered++].arg = arg;
    return 0;
}

void abort(void) {
    fflush(stdout);
    host_exit(134);
}

void exit(int code) {
    while (registered > 0) {
        registered--;
        handlers[registered].run(handlers[registered].arg);
    }
    fflush(stdout);
    host_exit(code & 255);
}

/* Each block has its size class in the word before it. A freed block goes on
 * the list of its class. Fresh blocks come from the end of memory. Classes
 * are 16 bytes apart at first, then four to each power of two. */
enum { HEADER = 8, GRAIN = 16, SMALL = 1024, FINE = SMALL / GRAIN, STEPS = 4, CLASSES = FINE + STEPS * 40 };
extern char __heap_base;
static uintptr_t top, limit;
static void *freed[CLASSES];

static size_t class_of(size_t n) {
    if (n <= SMALL) return n ? (n - 1) / GRAIN : 0;
    int bit = 63 - __builtin_clzl(n - 1);
    return FINE + (size_t)(bit - 10) * STEPS + (((n - 1) >> (bit - 2)) & 3);
}

static size_t class_size(size_t c) {
    if (c < FINE) return (c + 1) * GRAIN;
    c -= FINE;
    return ((size_t)(c % STEPS) + STEPS + 1) << (c / STEPS + 8);
}

static int reserve(uintptr_t end) {
    if (end <= limit) return 1;
    size_t need = (end - limit + PAGE - 1) / PAGE, extra = limit / PAGE / 8;
    if (__builtin_wasm_memory_grow(0, need + extra) == (size_t)-1) {
        if (__builtin_wasm_memory_grow(0, need) == (size_t)-1) return 0;
    }
    limit = __builtin_wasm_memory_size(0) * PAGE;
    return 1;
}

static _Noreturn void exhausted(void) {
    fputs("fatal: out of memory\n", stderr);
    abort();
}

void *malloc(size_t n) {
    if (n > PTRDIFF_MAX / 4) exhausted();
    size_t c = class_of(n);
    void *p = freed[c];
    if (p) {
        freed[c] = *(void **)p;
        return p;
    }
    if (!top) {
        top = ((uintptr_t)&__heap_base + GRAIN - 1) / GRAIN * GRAIN + GRAIN;
        limit = __builtin_wasm_memory_size(0) * PAGE;
    }
    /* Sizes are multiples of 16, so a header takes the last word of a grain. */
    size_t span = class_size(c) + GRAIN;
    if (!reserve(top + span)) exhausted();
    p = (void *)top;
    top += span;
    ((size_t *)p)[-1] = c;
    return p;
}

void free(void *p) {
    if (!p) return;
    size_t c = ((size_t *)p)[-1];
    *(void **)p = freed[c];
    freed[c] = p;
}

void *calloc(size_t n, size_t size) {
    size_t bytes;
    if (__builtin_mul_overflow(n, size, &bytes)) exhausted();
    return memset(malloc(bytes), 0, bytes);
}

void *realloc(void *p, size_t n) {
    if (!p) return malloc(n);
    size_t size = class_size(((size_t *)p)[-1]);
    if (n <= size) return p;
    void *q = malloc(n);
    memcpy(q, p, size);
    free(p);
    return q;
}

void *memcpy(void *restrict to, const void *restrict from, size_t n) {
    __asm__("local.get %0\nlocal.get %1\nlocal.get %2\nmemory.copy 0, 0" ::"r"(to), "r"(from), "r"(n) : "memory");
    return to;
}

void *memmove(void *to, const void *from, size_t n) {
    return memcpy(to, from, n);
}

void *memset(void *to, int byte, size_t n) {
    __asm__("local.get %0\nlocal.get %1\nlocal.get %2\nmemory.fill 0" ::"r"(to), "r"(byte), "r"(n) : "memory");
    return to;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *x = a, *y = b;
    for (; n >= 8; n -= 8, x += 8, y += 8) {
        uint64_t p, q;
        __builtin_memcpy(&p, x, 8);
        __builtin_memcpy(&q, y, 8);
        if (p != q) break;
    }
    for (; n; n--, x++, y++)
        if (*x != *y) return *x - *y;
    return 0;
}

void *memchr(const void *s, int c, size_t n) {
    const unsigned char *p = s;
    for (; n; n--, p++)
        if (*p == (unsigned char)c) return (void *)p;
    return NULL;
}

size_t strlen(const char *s) {
    const char *p = s;
    while (*p) p++;
    return (size_t)(p - s);
}

int strncmp(const char *a, const char *b, size_t n) {
    for (; n; n--, a++, b++)
        if (*a != *b || !*a) return (unsigned char)*a - (unsigned char)*b;
    return 0;
}

int strcmp(const char *a, const char *b) {
    return strncmp(a, b, SIZE_MAX);
}

int isspace(int c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}

static int decimal(int c) {
    return c >= '0' && c <= '9';
}

long strtol(const char *s, char **end, int base) {
    const char *p = s;
    if (base != 10) abort();
    while (isspace((unsigned char)*p)) p++;
    int negative = *p == '-';
    if (*p == '-' || *p == '+') p++;
    if (!decimal(*p)) {
        if (end) *end = (char *)s;
        return 0;
    }
    long n = 0;
    int over = 0;
    for (; decimal(*p); p++)
        over |= __builtin_mul_overflow(n, 10, &n) || __builtin_sub_overflow(n, *p - '0', &n);
    if (end) *end = (char *)p;
    over |= !negative && n == LONG_MIN;
    if (over) {
        errno = ERANGE;
        return negative ? LONG_MIN : LONG_MAX;
    }
    return negative ? n : -n;
}

/* Naturals of a fixed size, for the exact comparison below. The longest is
 * about 3,900 bits: 800 digits scaled by the widest exponent. */
enum { LIMBS = 160, DIGITS = 800 };
typedef struct {
    uint32_t limb[LIMBS];
} Nat;

static void nat_step(Nat *n, uint32_t scale, uint32_t add) {
    uint64_t carry = add;
    for (int i = 0; i < LIMBS; i++) {
        carry += (uint64_t)n->limb[i] * scale;
        n->limb[i] = (uint32_t)carry;
        carry >>= 32;
    }
}

static int nat_bits(const Nat *n) {
    for (int i = LIMBS - 1; i >= 0; i--)
        if (n->limb[i]) return i * 32 + 32 - __builtin_clz(n->limb[i]);
    return 0;
}

static void nat_shift(Nat *n, int by) {
    int limbs = by / 32, bits = by % 32;
    for (int i = LIMBS - 1; i >= 0; i--) {
        uint64_t high = i >= limbs ? n->limb[i - limbs] : 0;
        uint64_t low = i > limbs ? n->limb[i - limbs - 1] : 0;
        n->limb[i] = (uint32_t)(((high << 32 | low) << bits) >> 32);
    }
}

static int nat_less(const Nat *a, const Nat *b) {
    for (int i = LIMBS - 1; i >= 0; i--)
        if (a->limb[i] != b->limb[i]) return a->limb[i] < b->limb[i];
    return 0;
}

static void nat_subtract(Nat *a, const Nat *b) {
    int64_t borrow = 0;
    for (int i = 0; i < LIMBS; i++) {
        borrow += (int64_t)a->limb[i] - b->limb[i];
        a->limb[i] = (uint32_t)borrow;
        borrow >>= 32;
    }
}

/* The double nearest to num / den, with ties to even. */
static double nearest(Nat *num, Nat *den) {
    /* Scale so that the quotient has 63 or 64 bits before the point. */
    int shift = 63 - (nat_bits(num) - nat_bits(den));
    nat_shift(shift > 0 ? num : den, shift > 0 ? shift : -shift);
    nat_shift(den, 63);
    uint64_t q = 0;
    for (int i = 0; i < 64; i++) {
        q <<= 1;
        if (!nat_less(num, den)) {
            nat_subtract(num, den);
            q |= 1;
        }
        nat_shift(num, 1);
    }
    int rest = nat_bits(num) != 0, exponent = 63 - shift;
    if (!(q >> 63)) {
        q <<= 1;
        exponent--;
    }
    if (exponent > 1023) return HUGE_VAL;
    int tiny = exponent < -1022, drop = tiny ? 11 - 1022 - exponent : 11;
    if (drop > 64) return 0;
    uint64_t kept = drop == 64 ? 0 : q >> drop, half = 1UL << (drop - 1), lost = q & (half * 2 - 1);
    if (lost > half || (lost == half && (rest || (kept & 1)))) kept++;
    uint64_t bits = kept + (tiny ? 0 : (uint64_t)(exponent + 1022) << 52);
    double d;
    __builtin_memcpy(&d, &bits, sizeof d);
    return d;
}

static size_t word(const char *p, const char *lower) {
    size_t n = 0;
    while (lower[n] && (p[n] | 32) == lower[n]) n++;
    return lower[n] ? 0 : n;
}

double strtod(const char *s, char **end) {
    const char *p = s;
    while (isspace((unsigned char)*p)) p++;
    int negative = *p == '-';
    if (*p == '-' || *p == '+') p++;
    double d = 0;
    size_t n;
    if ((n = word(p, "infinity")) || (n = word(p, "inf"))) {
        d = HUGE_VAL;
        p += n;
    } else if ((n = word(p, "nan"))) {
        d = NAN;
        p += n;
    } else {
        Nat num = {{0}}, den = {{1}};
        uint64_t small = 0;
        long exponent = 0;
        int digits = 0, point = 0, any = 0, dropped = 0;
        for (;; p++) {
            if (*p == '.' && !point) {
                point = 1;
                continue;
            }
            if (!decimal(*p)) break;
            any = 1;
            exponent -= point;
            if (!digits && *p == '0') continue;
            if (digits == DIGITS) {
                dropped |= *p != '0';
                exponent++;
                continue;
            }
            digits++;
            if (digits < 19) small = small * 10 + (uint64_t)(*p - '0');
            nat_step(&num, 10, (uint32_t)(*p - '0'));
        }
        if (!any) {
            if (end) *end = (char *)s;
            return 0;
        }
        if ((*p | 32) == 'e') {
            const char *q = p + 1;
            int minus = *q == '-';
            if (*q == '-' || *q == '+') q++;
            if (decimal(*q)) {
                long e = 0;
                for (; decimal(*q); q++)
                    if (e < 1L << 40) e = e * 10 + (*q - '0');
                exponent += minus ? -e : e;
                p = q;
            }
        }
        if (dropped) {
            nat_step(&num, 10, 1);
            exponent--;
            digits++;
        }
        static const double tens[] = {1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
                                      1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
                                      1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};
        if (!digits || digits + exponent < -330) d = 0;
        else if (digits + exponent > 310) d = HUGE_VAL;
        else if (digits < 16 && exponent >= -22 && exponent <= 22)
            /* Both operands are exact, so one operation rounds once. */
            d = exponent < 0 ? (double)small / tens[-exponent] : (double)small * tens[exponent];
        else {
            for (long i = exponent; i > 0; i--) nat_step(&num, 10, 0);
            for (long i = exponent; i < 0; i++) nat_step(&den, 10, 0);
            d = nearest(&num, &den);
        }
    }
    if (end) *end = (char *)p;
    return negative ? -d : d;
}

struct File {
    int fd;
    size_t at, held;
    char data[BUFSIZ];
};
static FILE input = {.fd = STDIN}, output = {.fd = STDOUT}, errors = {.fd = STDERR};
FILE *const stdin = &input;
FILE *const stdout = &output;
FILE *const stderr = &errors;

int fflush(FILE *f) {
    if (f && f->fd != STDIN && f->held) {
        host_write(f->fd, f->data, f->held);
        f->held = 0;
    }
    return 0;
}

size_t fwrite(const void *from, size_t size, size_t n, FILE *f) {
    size_t bytes = size * n;
    if (f->held + bytes > sizeof f->data || f->fd == STDERR) fflush(f);
    if (bytes > sizeof f->data || f->fd == STDERR) {
        if (bytes) host_write(f->fd, from, bytes);
        return n;
    }
    memcpy(f->data + f->held, from, bytes);
    f->held += bytes;
    return n;
}

int fputc(int c, FILE *f) {
    char byte = (char)c;
    fwrite(&byte, 1, 1, f);
    return (unsigned char)c;
}

int putchar(int c) {
    return fputc(c, stdout);
}

int fputs(const char *s, FILE *f) {
    fwrite(s, 1, strlen(s), f);
    return 0;
}

/* The host stream supplies bytes or EOF. File opens fail before a stream
 * is created, so there is no persistent stream error to clear. */
int ferror(FILE *f) {
    (void)f;
    return 0;
}

void clearerr(FILE *f) {
    (void)f;
}

int fgetc(FILE *f) {
    if (f->at == f->held) {
        f->at = 0;
        f->held = host_read(f->fd, f->data, sizeof f->data);
        if (!f->held) return EOF;
    }
    return (unsigned char)f->data[f->at++];
}

size_t fread(void *to, size_t size, size_t n, FILE *f) {
    size_t got = 0, want = size * n;
    for (int c; got < want && (c = fgetc(f)) != EOF; got++) ((char *)to)[got] = (char)c;
    return size ? got / size : 0;
}

ssize_t getline(char **line, size_t *cap, FILE *f) {
    size_t n = 0;
    for (int c; (c = fgetc(f)) != EOF;) {
        if (!*line || n + 2 > *cap) {
            *cap = *cap < 64 ? 128 : *cap * 2;
            *line = realloc(*line, *cap);
        }
        (*line)[n++] = (char)c;
        if (c == '\n') break;
    }
    if (!n) return -1;
    (*line)[n] = 0;
    return (ssize_t)n;
}

static int unsupported(int code) {
    errno = code;
    return -1;
}

FILE *fopen(const char *path, const char *mode) {
    (void)path;
    (void)mode;
    unsupported(ENOSYS);
    return NULL;
}

int fclose(FILE *f) {
    return fflush(f);
}

int fseek(FILE *f, long at, int from) {
    (void)f;
    (void)at;
    (void)from;
    return unsupported(EBADF);
}

long ftell(FILE *f) {
    (void)f;
    return unsupported(EBADF);
}

int remove(const char *path) {
    (void)path;
    return unsupported(ENOSYS);
}

int system(const char *line) {
    (void)line;
    return unsupported(ENOSYS);
}

/* The one device a program can open is the source of entropy. */
int open(const char *path, int flags, ...) {
    (void)flags;
    return strcmp(path, "/dev/urandom") ? unsupported(ENOENT) : ENTROPY;
}

ssize_t read(int fd, void *to, size_t n) {
    if (fd != ENTROPY) return unsupported(EBADF);
    host_random(to, n);
    return (ssize_t)n;
}

int close(int fd) {
    (void)fd;
    return 0;
}

int clock_gettime(int id, struct timespec *t) {
    const long second = 1000000000;
    long now = host_clock(id);
    t->tv_sec = now / second;
    t->tv_nsec = now % second;
    return 0;
}

/* Formatting covers the conversions that the runtime uses and refuses any
 * other. A null file means the output goes to the given span. */
typedef struct {
    FILE *file;
    char *to;
    size_t cap, n;
} Sink;

static void emit(Sink *k, const char *s, size_t n) {
    if (k->file) fwrite(s, 1, n, k->file);
    else
        for (size_t i = 0; i < n && k->n + i + 1 < k->cap; i++) k->to[k->n + i] = s[i];
    k->n += n;
}

static void number(Sink *k, unsigned long v, int negative, unsigned base, int width) {
    char text[32];
    int at = sizeof text;
    do text[--at] = "0123456789abcdef"[v % base];
    while (v /= base);
    while ((int)sizeof text - at < width) text[--at] = '0';
    if (negative) text[--at] = '-';
    emit(k, text + at, sizeof text - (size_t)at);
}

static int format(Sink *k, const char *f, va_list xs) {
    for (; *f; f++) {
        const char *start = f;
        while (*f && *f != '%') f++;
        emit(k, start, (size_t)(f - start));
        if (!*f) break;
        f++;
        int width = 0;
        if (*f == '0')
            while (decimal(*f)) width = width * 10 + (*f++ - '0');
        int wide = *f == 'l' || *f == 'z';
        f += wide;
        if (*f == 'd') {
            long v = wide ? va_arg(xs, long) : va_arg(xs, int);
            number(k, v < 0 ? -(unsigned long)v : (unsigned long)v, v < 0, 10, width);
        } else if (*f == 'u' || *f == 'x') {
            unsigned long v = wide ? va_arg(xs, unsigned long) : va_arg(xs, unsigned);
            number(k, v, 0, *f == 'x' ? 16 : 10, width);
        } else if (*f == 's') {
            const char *s = va_arg(xs, const char *);
            emit(k, s, strlen(s));
        } else if (*f == 'c') {
            char c = (char)va_arg(xs, int);
            emit(k, &c, 1);
        } else abort();
    }
    if (!k->file && k->cap) k->to[k->n < k->cap ? k->n : k->cap - 1] = 0;
    return (int)k->n;
}

#define FORMAT(sink, f)            \
    Sink k = sink;                 \
    va_list xs;                    \
    va_start(xs, f);               \
    int n = format(&k, f, xs);     \
    va_end(xs);                    \
    return n

int fprintf(FILE *file, const char *f, ...) {
    FORMAT({.file = file}, f);
}

int printf(const char *f, ...) {
    FORMAT({.file = stdout}, f);
}

int snprintf(char *to, size_t cap, const char *f, ...) {
    FORMAT(((Sink){.to = to, .cap = cap}), f);
}

int pthread_attr_init(pthread_attr_t *a) {
    (void)a;
    return 0;
}

int pthread_attr_setstacksize(pthread_attr_t *a, size_t n) {
    (void)a;
    (void)n;
    return 0;
}

int pthread_attr_destroy(pthread_attr_t *a) {
    (void)a;
    return 0;
}

static void *answer;

int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*run)(void *), void *arg) {
    (void)t;
    (void)a;
    answer = run(arg);
    return 0;
}

int pthread_join(pthread_t t, void **result) {
    (void)t;
    *result = answer;
    return 0;
}

/* Clang calls 128-bit multiplication by this name. */
__int128 __multi3(__int128 a, __int128 b) {
    uint64_t low = (uint64_t)a, by = (uint64_t)b, mask = UINT32_MAX;
    uint64_t a0 = low & mask, a1 = low >> 32, b0 = by & mask, b1 = by >> 32;
    uint64_t p = a0 * b0, q = a1 * b0 + (p >> 32), r = a0 * b1 + (q & mask);
    uint64_t high = a1 * b1 + (q >> 32) + (r >> 32);
    high += low * (uint64_t)(b >> 64) + (uint64_t)(a >> 64) * by;
    return (__int128)((unsigned __int128)high << 64 | (r << 32 | (p & mask)));
}

/* Divide two words by one that has its top bit set, when the quotient fits
 * one word. Each half of the quotient is guessed from the top half of the
 * divisor and is at most two too large. */
static uint64_t divide(uint64_t high, uint64_t low, uint64_t by) {
    uint64_t mask = UINT32_MAX, top_half = by >> 32, low_half = by & mask, q = 0;
    for (int part = 32; part >= 0; part -= 32) {
        uint64_t next = low >> part & mask, guess = high / top_half, left = high % top_half;
        while (guess > mask || guess * low_half > (left << 32 | next)) {
            guess--;
            left += top_half;
            if (left > mask) break;
        }
        high = (high << 32 | next) - guess * by;
        q = q << 32 | guess;
    }
    return q;
}

/* Clang calls 128-bit division by this name. The runtime divides by single
 * limbs only. */
unsigned __int128 __udivti3(unsigned __int128 a, unsigned __int128 b) {
    uint64_t by = (uint64_t)b, high = (uint64_t)(a >> 64), low = (uint64_t)a;
    if (b >> 64 || !by) abort();
    uint64_t q = high / by;
    high %= by;
    int shift = __builtin_clzl(by);
    if (shift) {
        high = high << shift | low >> (64 - shift);
        low <<= shift;
    }
    return (unsigned __int128)q << 64 | divide(high, low, by << shift);
}

/* The host stores the arguments and then the settings as C strings in one
 * vector, each part ended by a null. */
extern void __wasm_call_ctors(void);
extern int main(int, char **);
static char **settings;

char *getenv(const char *name) {
    size_t n = strlen(name);
    for (char **s = settings; s && *s; s++)
        if (!strncmp(*s, name, n) && (*s)[n] == '=') return *s + n + 1;
    return NULL;
}

__attribute__((export_name("start"))) void start(int argc, char **argv) {
    settings = argv + argc + 1;
    __wasm_call_ctors();
    exit(main(argc, argv));
}
