/* Linked only into recorded programs. The same worker runs guest code on both
 * backends. Its cursor belongs to the process, never to a captured stack. */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#include "prism_internal.h"
#include <fcntl.h>
#include <stdint.h>
#include <sys/stat.h>
#include <sys/file.h>
#include <unistd.h>
#include "durable_sync.h"

static FILE *diagnostic;
static FILE *error_stream(void) { return diagnostic ? diagnostic : stderr; }
static _Noreturn void host_exit(int code);

/* Keep the seed's argument convention, parsers, UTF-8 checks, result tags
 * and rendering. Unsupported host entries deliberately have no public symbol. */
#undef stderr
#define stderr error_stream()
#define main live_main
#define exit host_exit
#define prism_exit live_exit
#define prism_system live_system
#define prism_probe_enabled live_probe
#define prism_prim_read_int live_read_int
#define prism_prim_read_line live_read_line
#define prism_print_int live_print
#define prism_print_nl live_newline
#define prism_prim_args_count live_count
#define prism_prim_arg live_arg
#define prism_prim_getenv live_env
#define prism_prim_read_file live_read
#define prism_prim_read_bytes live_bytes
#define prism_prim_file_exists live_exists
#define prism_prim_write_bytes live_write_bytes
#define prism_write_file live_write
#define prism_append_file live_append
#define prism_remove_file live_remove
#define prism_eprint live_eprint
#define prism_prim_wall_now live_wall
#define prism_prim_mono_now live_mono
#define prism_prim_entropy live_entropy
#define prism_prim_rand live_rand
#define prism_srand live_seed
#include "prism_io.c"
#undef main
#undef exit
#undef prism_exit
#undef prism_prim_read_int
#undef prism_prim_read_line
#undef prism_print_int
#undef prism_print_nl
#undef prism_prim_args_count
#undef prism_prim_arg
#undef prism_prim_getenv
#undef prism_prim_read_file
#undef prism_prim_read_bytes
#undef prism_prim_file_exists
#undef prism_prim_write_bytes
#undef prism_write_file
#undef prism_append_file
#undef prism_remove_file
#undef prism_eprint
#undef prism_prim_wall_now
#undef prism_prim_mono_now
#undef prism_prim_entropy
#undef prism_prim_rand
#undef prism_srand

#undef prism_print_float
extern void live_print_float(long);
extern long prism_show_float(long);
enum operation {
    COUNT = 1,
    ARG,
    ENV,
    EXISTS,
    READ,
    BYTES,
    WRITE,
    APPEND,
    WRITE_BYTES,
    REMOVE,
    LINE,
    INTEGER,
    PRINT,
    FLOAT,
    NEWLINE,
    STDERR_TEXT,
    EXIT,
    RETURN,
    WALL,
    MONO,
    ENTROPY,
    RANDOM,
    SEED
};
static const char *const names[] = {
    "end",        "argc",       "arg",         "getenv",      "file_exists", "read_file",
    "read_bytes", "write_file", "append_file", "write_bytes", "remove_file", "read_line",
    "read_int",   "print",      "print_float", "newline",     "eprint",      "exit",
    "return",     "wall",       "monotonic",   "entropy",     "random",      "seed"};
enum { DIGEST = 64, LIMIT = 128 * 1024 * 1024, REFUSAL = 125 };
static const char magic[] = "prism.native.trace/1\n";
typedef struct {
    const void *data;
    size_t len;
} span;
static const span empty = {"", 0};
static struct {
    unsigned char *data;
    size_t size, capacity, cursor, event;
    int fd, replay;
    enum operation current;
} tape;

static _Noreturn void refuse(const char *reason) {
    fprintf(stderr, "E7501: event %zu (%s): %s\n", tape.event,
            tape.event ? names[tape.current] : "trace", reason);
    exit(REFUSAL);
}

static span text(long s) { return (span){prism_str_data(s), (size_t)prism_str_len_bytes(s)}; }
static span buffer(long b) { return (span){prism_buf_ptr(b), (size_t)prism_buf_len(b)}; }
static span number(unsigned char bytes[8], long n) {
    for (unsigned i = 0; i < 8; i++)
        bytes[i] = (uint64_t)n >> (i * 8);
    return (span){bytes, 8};
}
static long integer(span s) {
    if (s.len != 8)
        refuse("invalid integer result");
    uint64_t n = 0;
    for (unsigned i = 0; i < 8; i++)
        n |= (uint64_t)((const unsigned char *)s.data)[i] << (8 * i);
    return (long)n;
}
static void put(span s) {
    if (s.len > LIMIT - tape.size)
        refuse("recording too large");
    if (s.len > tape.capacity - tape.size) {
        size_t cap = tape.capacity ? tape.capacity : 4096;
        while (cap < tape.size + s.len)
            cap *= 2;
        tape.data = realloc(tape.data, cap);
        if (!tape.data)
            refuse("allocation failed");
        tape.capacity = cap;
    }
    if (s.len)
        memcpy(tape.data + tape.size, s.data, s.len);
    tape.size += s.len;
}
static span take(size_t n) {
    if (n > tape.size - tape.cursor)
        refuse("truncated observation");
    span part = {tape.data + tape.cursor, n};
    tape.cursor += n;
    return part;
}
static void expect(span s, const char *why) {
    span got = take(s.len);
    if (s.len && memcmp(s.data, got.data, s.len))
        refuse(why);
}
static void field(span s) {
    unsigned char b[8];
    span length = number(b, (long)s.len);
    if (tape.replay) {
        expect(length, "argument length mismatch");
        expect(s, "argument mismatch");
    } else {
        put(length);
        put(s);
    }
}
/* A debugger reads this private projection only after replay validates
 * the entire stream. Do not copy file contents, argv or environment data. */
static FILE *timeline, *projection;

static void event_row(enum operation op, span value) {
    if (!timeline || op == RETURN)
        return;
    fprintf(timeline, "{\"op\":\"%s\",\"preview\":\"", names[op]);
    const unsigned char *data = value.data;
    for (size_t i = 0; i < value.len; i++) {
        unsigned char c = data[i];
        if (c < 32 || c == '"' || c == '\\')
            fprintf(timeline, "\\u%04x", (unsigned)c);
        else
            fputc(c, timeline);
    }
    fputs("\"}\n", timeline);
}

/* Durable logs commit one observation at a time. A torn final append is
 * discarded. An external write between execution and commit can be repeated. */
static int durable;
static size_t committed;
static void persist(span s) {
    size_t off = 0;
    while (off < s.len) {
        ssize_t n = write(tape.fd, (const char *)s.data + off, s.len - off);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            refuse("log write failed");
        off += n;
    }
}
static void checkpoint(void) {
    unsigned char b[8];
    long n = (long)(tape.size - committed);
    long hash = prism_blake3_bytes(tape.data + committed, n);
    persist(number(b, n));
    persist(number(b, ~n));
    persist((span){tape.data + committed, (size_t)n});
    persist(text(hash));
    prism_rc_dec(hash);
    if (prism_durable_sync(tape.fd))
        refuse("log commit failed");
    committed = tape.size;
}
static void resume_log(const char *path, span program) {
    static const char format[] = "prism.durable/1\n";
    struct stat st;
    int fd = open(path, O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0600);
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
        st.st_nlink != 1 || (st.st_mode & 077) || flock(fd, LOCK_EX | LOCK_NB) ||
        fstat(fd, &st) || st.st_size > 5L * LIMIT)
        refuse("expected a private unlocked durable log");
    tape.fd = fd;
    durable = 1;
    size_t size = (size_t)st.st_size, off = 0;
    unsigned char *raw = malloc(size ? size : 1);
    if (!raw)
        refuse("log allocation failed");
    while (off < size) {
        ssize_t got = read(fd, raw + off, size - off);
        if (got < 0 && errno == EINTR)
            continue;
        if (got <= 0)
            refuse("log read failed");
        off += got;
    }
    size_t header = sizeof format - 1;
    /* No effect runs before the header is durable. Only complete an
     * interrupted creation if every surviving byte matches this program. */
    unsigned char expected[sizeof format - 1 + DIGEST];
    memcpy(expected, format, header);
    memcpy(expected + header, program.data, DIGEST);
    if (memcmp(raw, expected, size < sizeof expected ? size : sizeof expected))
        refuse("durable program or library mismatch");
    if (size < sizeof expected) {
        persist((span){expected + size, sizeof expected - size});
        if (prism_durable_sync(fd))
            refuse("log creation failed");
    } else {
        off = sizeof expected;
        while (size - off >= 16) {
            long n = integer((span){raw + off, 8});
            if (n < 26 || n > LIMIT || integer((span){raw + off + 8, 8}) != ~n)
                refuse("invalid durable frame length");
            if (size - off < 16 + (size_t)n + DIGEST)
                break;
            unsigned char *data = raw + off + 16;
            long hash = prism_blake3_bytes(data, n);
            if (memcmp(prism_str_data(hash), data + n, DIGEST))
                refuse("durable checksum mismatch");
            prism_rc_dec(hash);
            put((span){data, (size_t)n});
            off += 16 + (size_t)n + DIGEST;
        }
        if (off != size && (ftruncate(fd, (off_t)off) || lseek(fd, 0, SEEK_END) < 0))
            refuse("cannot recover incomplete log");
    }
    free(raw);
    committed = tape.size;
    tape.replay = committed != 0;
}
static void request(enum operation op, span a, span b) {
    if (durable && tape.cursor == committed)
        tape.replay = 0;
    ++tape.event;
    tape.current = op;
    unsigned char tag = op;
    if (tape.replay) {
        unsigned char got = *(const unsigned char *)take(1).data;
        if (tag != got) {
            fprintf(stderr, "E7501: event %zu: expected %s, observed %s\n", tape.event,
                    got <= SEED ? names[got] : "unknown", names[op]);
            exit(REFUSAL);
        }
    } else
        put((span){&tag, 1});
    field(a);
    field(b);
    if (projection && op == PRINT && a.len)
        fwrite(a.data, 1, a.len, projection);
    if (projection && op == NEWLINE)
        fputc('\n', projection);
    if (timeline && op != FLOAT && op != LINE && op != INTEGER)
        event_row(op, op == PRINT || op == STDERR_TEXT ? a :
                  op == NEWLINE ? (span){"\n", 1} : empty);
}
enum outcome { OK, ERROR_RESULT, HALT };
static void answer(unsigned char kind, span s) {
    put((span){&kind, 1});
    field(s);
    /* Stream writes must be flushed before their observations commit. */
    if (durable && (tape.current < PRINT || tape.current > STDERR_TEXT))
        checkpoint();
}

/* The digest covers the domain/version, fixed-width program pin, and all
 * frames. A partial recording has no valid footer and is never resumed. */
static void seal(void) {
    if (durable) {
        if (tape.replay && tape.cursor != tape.size)
            refuse("unused durable observations");
        if (close(tape.fd))
            refuse("log close failed");
    } else if (tape.replay) {
        if (tape.cursor != tape.size)
            refuse("unused observations");
    } else {
        long hash = prism_blake3_bytes(tape.data, (long)tape.size);
        put(text(hash));
        prism_rc_dec(hash);
        size_t off = 0;
        while (off < tape.size) {
            ssize_t n = write(tape.fd, tape.data + off, tape.size - off);
            if (n < 0 && errno == EINTR)
                continue;
            if (n <= 0)
                refuse("trace write failed");
            off += n;
        }
        if (prism_durable_sync(tape.fd) || close(tape.fd))
            refuse("trace commit failed");
    }
    if (timeline) {
        if (ferror(timeline) || fclose(timeline))
            refuse("debug stream write failed");
        timeline = NULL;
    }
    if (projection && (ferror(projection) || fclose(projection)))
        refuse("stdout projection failed");
    free(tape.data);
}
static span response(int *error) {
    unsigned char kind = *(const unsigned char *)take(1).data;
    span data = take((size_t)integer(take(8)));
    if (kind == HALT) {
        if (tape.cursor != tape.size)
            refuse("extra observations after failure");
        fwrite(data.data, 1, data.len, stderr);
        seal();
        exit(1);
    }
    if (kind != OK && !(kind == ERROR_RESULT && error))
        refuse("invalid result tag");
    if (error)
        *error = kind == ERROR_RESULT;
    return data;
}
static void unit(enum operation op, span a, span b) {
    request(op, a, b);
    if (!tape.replay)
        answer(OK, empty);
    else if (response(NULL).len)
        refuse("invalid unit result");
}

static void load_trace(const char *file) {
    int fd = open(file, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_size > LIMIT ||
        st.st_size < DIGEST || st.st_uid != geteuid() || (st.st_mode & 077))
        refuse("expected a private native trace");
    FILE *in = fdopen(fd, "rb");
    tape.size = (size_t)st.st_size - DIGEST;
    tape.data = malloc(tape.size + DIGEST);
    if (!in || !tape.data || fread(tape.data, 1, tape.size + DIGEST, in) != tape.size + DIGEST ||
        fgetc(in) != EOF || ferror(in))
        refuse("trace read failed");
    fclose(in);
    long hash = prism_blake3_bytes(tape.data, (long)tape.size);
    if (memcmp(prism_str_data(hash), tape.data + tape.size, DIGEST))
        refuse("trace checksum mismatch");
    prism_rc_dec(hash);
}
int main(int argc, char **argv) {
    if (argc < 4 || strlen(argv[3]) != DIGEST)
        refuse("missing program pin");
    span header = {magic, sizeof magic - 1}, program = {argv[3], DIGEST};
    if (!strcmp(argv[1], "replay") || !strcmp(argv[1], "debug")) {
        if (!strcmp(argv[1], "debug")) {
            if (argc != 5)
                refuse("missing debug stream");
            int fd = open(argv[4], O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
            if (fd < 0 || !(timeline = fdopen(fd, "w")))
                refuse("cannot create debug stream");
            argc--;
        }
        tape.replay = 1;
        load_trace(argv[2]);
        expect(header, "unsupported trace version");
        expect(program, "program or library mismatch");
    } else if (!strcmp(argv[1], "durable")) {
        resume_log(argv[2], program);
    } else if (!strcmp(argv[1], "record") || !strcmp(argv[1], "record-graph")) {
        if (!strcmp(argv[1], "record-graph")) {
            if (argc < 5)
                refuse("missing stdout projection");
            int fd = open(argv[4], O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
            if (fd < 0 || !(projection = fdopen(fd, "wb")))
                refuse("cannot create stdout projection");
            memmove(argv + 4, argv + 5, (size_t)(argc - 4) * sizeof(*argv));
            argc--;
        }
        tape.fd = open(argv[2], O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
        if (tape.fd < 0)
            refuse("cannot create new trace");
        put(header);
        put(program);
    } else
        refuse("invalid trace mode");
    int rc = live_main(argc - 3, argv + 3);
    if (rc != 0)
        refuse("guest failed to start");
    unit(RETURN, empty, empty);
    seal();
    return rc;
}

/* Capture a failing native read's diagnostic as its final result. The live
 * parser exits on malformed integers, missing files and invalid UTF-8. */
static char *message;
static size_t message_size;
static void start_read(void) {
    diagnostic = open_memstream(&message, &message_size);
    if (!diagnostic)
        refuse("cannot capture input diagnostics");
}
static void end_read(void) {
    FILE *stream = diagnostic;
    diagnostic = NULL;
    if (fclose(stream))
        refuse("cannot capture input diagnostics");
}
static _Noreturn void host_exit(int code) {
    if (diagnostic) {
        end_read();
        answer(HALT, (span){message, message_size});
        fwrite(message, 1, message_size, stderr);
        free(message);
        seal();
    }
    exit(code);
}
static long input(enum operation op, span key, long arg) {
    request(op, key, empty);
    if (tape.replay) {
        if (op == LINE)
            fflush(stdout);
        span result = response(NULL);
        if (durable && op == RANDOM)
            (void)live_rand();
        if (timeline && op == LINE && prism_utf8_valid(result.data, (long)result.len))
            event_row(op, result);
        if (timeline && op == INTEGER) {
            char digits[32];
            int n = snprintf(digits, sizeof digits, "%ld", integer(result));
            event_row(op, (span){digits, (size_t)n});
        }
        if (op == COUNT || op == EXISTS || op == WALL || op == MONO || op == RANDOM)
            return integer(result);
        if (op == INTEGER || op == ENTROPY)
            return prism_int_of_long(integer(result));
        if (op != BYTES && !prism_utf8_valid(result.data, (long)result.len))
            refuse("invalid UTF-8 result");
        long s = prism_str_lit(result.data, (long)result.len);
        if (op != BYTES)
            return s;
        long b = prism_buf_of_string(s);
        prism_rc_dec(s);
        return b;
    }
    long value;
    int can_fail = op == READ || op == BYTES || op == INTEGER || op == ENTROPY;
    if (can_fail)
        start_read();
    switch (op) {
    case COUNT:
        value = live_count();
        break;
    case ARG:
        value = live_arg(arg);
        break;
    case ENV:
        value = live_env(arg);
        break;
    case EXISTS:
        value = live_exists(arg);
        break;
    case READ:
        value = live_read(arg);
        break;
    case BYTES:
        value = live_bytes(arg);
        break;
    case INTEGER:
        value = live_read_int();
        break;
    case LINE:
        value = live_read_line();
        break;
    case WALL:
        value = live_wall();
        break;
    case MONO:
        value = live_mono();
        break;
    case RANDOM:
        value = live_rand();
        break;
    case ENTROPY:
        value = live_entropy();
        break;
    default:
        refuse("unknown input");
    }
    if (can_fail) {
        end_read();
        free(message);
        message = NULL;
        message_size = 0;
    }
    unsigned char b[8];
    if (op == COUNT || op == EXISTS || op == WALL || op == MONO || op == RANDOM)
        answer(OK, number(b, value));
    else if (op == INTEGER || op == ENTROPY) {
        long s = prism_show_int(value);
        char *digits = prism_str_cstr(s);
        answer(OK, number(b, strtol(digits, NULL, 10)));
        free(digits);
        prism_rc_dec(s);
    } else
        answer(OK, op == BYTES ? buffer(value) : text(value));
    return value;
}
long prism_prim_args_count(void) { return input(COUNT, empty, 0); }
long prism_prim_arg(long i) {
    unsigned char b[8];
    return input(ARG, number(b, i), i);
}
long prism_prim_getenv(long name) { return input(ENV, text(name), name); }
long prism_prim_file_exists(long path) { return input(EXISTS, text(path), path); }
long prism_prim_read_file(long path) { return input(READ, text(path), path); }
long prism_prim_read_bytes(long path) { return input(BYTES, text(path), path); }
long prism_prim_read_line(void) { return input(LINE, empty, 0); }
long prism_prim_read_int(void) { return input(INTEGER, empty, 0); }
long prism_prim_wall_now(void) { return input(WALL, empty, 0); }
long prism_prim_mono_now(void) { return input(MONO, empty, 0); }
long prism_prim_rand(void) { return input(RANDOM, empty, 0); }
long prism_prim_entropy(void) { return input(ENTROPY, empty, 0); }
void prism_srand(long seed) {
    unsigned char b[8];
    unit(SEED, number(b, seed), empty);
    if (durable || !tape.replay)
        live_seed(seed);
}

static long mutation(enum operation op, long path, long body) {
    request(op, text(path), op == WRITE_BYTES ? buffer(body) : text(body));
    if (tape.replay) {
        int error;
        span result = response(&error);
        if (error) {
            long msg = prism_str_lit(result.data, (long)result.len);
            return prism_ctor(1, 1, &msg);
        }
        if (result.len)
            refuse("invalid write result");
        return prism_file_ok();
    }
    long r = op == WRITE    ? live_write(path, body)
             : op == APPEND ? live_append(path, body)
                            : live_write_bytes(path, body);
    long *cell = (long *)r;
    if (cell[PRISM_TAG_W])
        answer(ERROR_RESULT, text(cell[PRISM_HDR_WORDS]));
    else
        answer(OK, empty);
    return r;
}
long prism_write_file(long path, long s) { return mutation(WRITE, path, s); }
long prism_append_file(long path, long s) { return mutation(APPEND, path, s); }
long prism_prim_write_bytes(long path, long b) { return mutation(WRITE_BYTES, path, b); }
long prism_remove_file(long path) {
    request(REMOVE, text(path), empty);
    if (tape.replay) {
        if (response(NULL).len)
            refuse("invalid remove result");
        return 0;
    }
    long result = live_remove(path);
    answer(OK, empty);
    return result;
}
static int emit_output(void) { return !timeline && !(durable && tape.replay); }
static void flush_output(FILE *stream) {
    if (durable) {
        if (fflush(stream))
            refuse("stream flush failed");
        checkpoint();
    }
}
void prism_print_int(long w) {
    if (!w)
        unit(PRINT, (span){"()", 2}, empty);
    else if (!(w & 1) && prism_tag_is_str(((long *)w)[PRISM_TAG_W]))
        unit(PRINT, text(w), empty);
    else {
        long s = prism_show_int(w);
        unit(PRINT, text(s), empty);
        prism_rc_dec(s);
    }
    if (emit_output()) {
        live_print(w);
        flush_output(stdout);
    }
}
void prism_print_float(long w) {
    unsigned char b[8];
    unit(FLOAT, number(b, w), empty);
    if (projection) {
        long shown = prism_show_float(w);
        span digits = text(shown);
        fwrite(digits.data, 1, digits.len, projection);
        prism_rc_dec(shown);
    }
    if (timeline) {
        long shown = prism_show_float(w);
        event_row(FLOAT, text(shown));
        prism_rc_dec(shown);
    } else if (emit_output()) {
        live_print_float(w);
        flush_output(stdout);
    }
}
void prism_print_nl(void) {
    unit(NEWLINE, empty, empty);
    if (emit_output()) {
        live_newline();
        flush_output(stdout);
    }
}
long prism_eprint(long w) {
    unit(STDERR_TEXT, text(w), empty);
    if (!emit_output())
        return 0;
    long result = live_eprint(w);
    flush_output(stderr);
    return result;
}
long prism_exit(long code) {
    unsigned char b[8];
    unit(EXIT, number(b, code), empty);
    int status = timeline ? 0 : (int)code;
    seal();
    exit(status);
}
