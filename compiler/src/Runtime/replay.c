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
#include "prism_timer.h"

static FILE *diagnostic;
static FILE *error_stream(void) { return diagnostic ? diagnostic : stderr; }
static _Noreturn void terminal_exit(long code);

/* Keep the seed's argument convention, parsers, UTF-8 checks, result tags
 * and rendering. Unsupported host entries deliberately have no public symbol. */
#undef stderr
#define stderr error_stream()
#define main live_main
#define PRISM_REPLAY_TRAPS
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
#undef PRISM_REPLAY_TRAPS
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
    SEED,
    REDACTED,
    WAIT_UNTIL
};
static const char *const names[] = {
    "end",        "argc",       "arg",         "getenv",      "file_exists", "read_file",
    "read_bytes", "write_file", "append_file", "write_bytes", "remove_file", "read_line",
    "read_int",   "print",      "print_float", "newline",     "eprint",      "exit",
    "return",     "wall",       "monotonic",   "entropy",     "random",      "seed", "redacted", "wait-until"};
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
static size_t private_suffix;
static int private_inputs;

/* Environment names are length-delimited. Fail closed on long names. */
static int credential(span key) {
    char name[256];
    if (key.len >= sizeof name) return 1;
    for (size_t i = 0; i < key.len; ++i) {
        unsigned char c = ((const unsigned char *)key.data)[i];
        if (!c) return 1;
        name[i] = c >= 'a' && c <= 'z' ? c - 'a' + 'A' : c;
    }
    name[key.len] = 0;
    static const char *const markers[] = {
        "TOKEN", "SECRET", "PASSWORD", "PASSWD", "KEY", "CREDENTIAL",
        "COOKIE", "AUTH", "DATABASE_URL", "BEARER", "PASSPHRASE"
    };
    for (size_t i = 0; i < sizeof markers / sizeof *markers; ++i)
        if (strstr(name, markers[i])) return 1;
    return 0;
}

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

/* Tests supply process-kill barriers in a separate translation unit. */
#ifndef PRISM_BOUNDARY
#define PRISM_BOUNDARY(point) ((void)0)
#endif
#ifndef PRISM_LOG_WRITE
#define PRISM_LOG_WRITE write
#endif

/* A complete intent without its observation is ambiguous. Never repeat an
 * external write on the strength of a missing local acknowledgement. */
static int durable;
static size_t committed;
enum { FRAME_OVERHEAD = 16 + DIGEST, JOURNAL_LIMIT = 5 * LIMIT };
static size_t journal_bytes;
static void persist(span s) {
    size_t off = 0;
    while (off < s.len) {
        ssize_t n = PRISM_LOG_WRITE(tape.fd, (const char *)s.data + off, s.len - off);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            refuse("log write failed");
        off += n;
    }
}
static void append_frame(span body) {
    unsigned char b[8];
    if (journal_bytes + FRAME_OVERHEAD + body.len > JOURNAL_LIMIT)
        refuse("durable journal full");
    long n = (long)body.len;
    long hash = prism_blake3_bytes(body.data, n);
    PRISM_BOUNDARY("before-frame");
    persist(number(b, n));
    persist(number(b, ~n));
    PRISM_BOUNDARY("frame-header");
    persist(body);
    PRISM_BOUNDARY("frame-body");
    persist(text(hash));
    prism_rc_dec(hash);
    PRISM_BOUNDARY("before-sync");
    if (prism_durable_sync(tape.fd))
        refuse("log commit failed");
    journal_bytes += FRAME_OVERHEAD + body.len;
    PRISM_BOUNDARY("after-sync");
}
static void checkpoint(void) {
    append_frame((span){tape.data + committed, tape.size - committed});
    committed = tape.size;
}

static int external_write(unsigned op) {
    return (op >= WRITE && op <= REMOVE) || (op >= PRINT && op <= STDERR_TEXT);
}

/* A journal-local request key binds the program, event ordinal and exact
 * encoded arguments. Equal payloads at distinct positions must not alias. */
enum { INTENT = 254, INTENT_SIZE = 2 + 8 + DIGEST };
static unsigned char program_id[DIGEST];

static void intent_bytes(unsigned char *out, size_t event, span request_bytes) {
    unsigned char id[DIGEST + 8 + DIGEST];
    memcpy(id, program_id, DIGEST);
    number(id + DIGEST, (long)event);
    long hash = prism_blake3_bytes(request_bytes.data, (long)request_bytes.len);
    memcpy(id + DIGEST + 8, prism_str_data(hash), DIGEST);
    prism_rc_dec(hash);
    long key = prism_blake3_bytes(id, sizeof id);
    out[0] = INTENT;
    out[1] = *(const unsigned char *)request_bytes.data;
    number(out + 2, (long)event);
    memcpy(out + 10, prism_str_data(key), DIGEST);
    prism_rc_dec(key);
}

static void begin_write(void) {
    /* Reserve space for the intent and at least an empty success reply. */
    size_t request_bytes = tape.size - committed;
    if (request_bytes + 9 > LIMIT - committed ||
        journal_bytes + 2 * FRAME_OVERHEAD + INTENT_SIZE + request_bytes + 9 > JOURNAL_LIMIT)
        refuse("no space for durable write receipt");
    unsigned char intent[INTENT_SIZE];
    intent_bytes(intent, tape.event, (span){tape.data + committed, tape.size - committed});
    PRISM_BOUNDARY("before-intent");
    append_frame((span){intent, sizeof intent});
    PRISM_BOUNDARY("before-write");
}

static size_t request_length(const unsigned char *frame, size_t n) {
    size_t pos = 1;
    for (int i = 0; i < 2; ++i) {
        if (n - pos < 8) refuse("short durable request");
        size_t len = (size_t)integer((span){frame + pos, 8});
        pos += 8;
        if (len > n - pos) refuse("short durable argument");
        pos += len;
    }
    if (n - pos < 9 || (size_t)integer((span){frame + pos + 1, 8}) != n - pos - 9)
        refuse("invalid durable response length");
    return pos;
}

/* Indexes are advisory. The raw Core and library digest remains the gate.
 * A v1 journal written before indexes starts immediately with observations. */
enum { DEFINITIONS = 253, INDEX_LIMIT = 8 * 1024 * 1024 };
static const char journal_magic[] = "prism.durable/1\n";
static const char *index_path, *old_index, *child_path;
static unsigned char *parent_log;
static size_t parent_start, parent_end;
static span child_program;

static void write_index(void) {
    if (!index_path) return;
    FILE *in = fopen(index_path, "rb");
    struct stat st;
    if (!in || fstat(fileno(in), &st) || st.st_size <= 0 || st.st_size > INDEX_LIMIT)
        refuse("invalid definition index");
    size_t len = (size_t)st.st_size;
    unsigned char *data = malloc(1 + DIGEST + len);
    if (!data || fread(data + 1 + DIGEST, 1, len, in) != len || fclose(in))
        refuse("cannot read definition index");
    data[0] = DEFINITIONS;
    memcpy(data + 1, program_id, DIGEST);
    append_frame((span){data, 1 + DIGEST + len});
    free(data);
}

static size_t read_index(unsigned char *raw, size_t size, size_t off, int mismatch) {
    if (size - off <= 16 || raw[off + 16] != DEFINITIONS) return off;
    long n = integer((span){raw + off, 8});
    if (n <= 1 + DIGEST || n > INDEX_LIMIT + 1 + DIGEST ||
        integer((span){raw + off + 8, 8}) != ~n)
        refuse("invalid definition index length");
    if (size - off < FRAME_OVERHEAD + (size_t)n) return off;
    unsigned char *data = raw + off + 16;
    long hash = prism_blake3_bytes(data, n);
    if (memcmp(data + n, prism_str_data(hash), DIGEST) ||
        memcmp(data + 1, raw + off - DIGEST, DIGEST))
        refuse("invalid durable definition index");
    prism_rc_dec(hash);
    if (mismatch && old_index) {
        FILE *out = fopen(old_index, "wbx");
        size_t len = (size_t)n - 1 - DIGEST;
        if (!out || fwrite(data + 1 + DIGEST, 1, len, out) != len || fclose(out))
            refuse("cannot report changed definitions");
    }
    return off + FRAME_OVERHEAD + (size_t)n;
}

static void resume_frames(unsigned char *raw, size_t size, size_t off) {
    const unsigned char *pending = NULL;
    size_t events = 0;
    int guarded = 0;
    while (size - off >= 16) {
        long n = integer((span){raw + off, 8});
        if (n < 26 || n > LIMIT || integer((span){raw + off + 8, 8}) != ~n)
            refuse("invalid durable frame length");
        if (size - off < 16 + (size_t)n + DIGEST) break;
        unsigned char *data = raw + off + 16;
        long hash = prism_blake3_bytes(data, n);
        if (memcmp(prism_str_data(hash), data + n, DIGEST))
            refuse("durable checksum mismatch");
        prism_rc_dec(hash);
        if (data[0] == INTENT) {
            if (pending || n != INTENT_SIZE || !external_write(data[1]) ||
                integer((span){data + 2, 8}) != (long)events + 1)
                refuse("invalid write intent");
            pending = data;
            guarded = 1;
        } else {
            size_t len = request_length(data, (size_t)n);
            ++events;
            if (pending) {
                unsigned char expected[INTENT_SIZE];
                intent_bytes(expected, events, (span){data, len});
                if (memcmp(pending, expected, sizeof expected))
                    refuse("write receipt does not match intent");
                pending = NULL;
            } else if (guarded && external_write(data[0])) {
                refuse("missing write intent");
            }
            if (child_path && (data[0] == EXIT || data[0] == RETURN)) {
                if (off + FRAME_OVERHEAD + (size_t)n != size)
                    refuse("extra events after termination");
                parent_end = off;
            } else {
                put((span){data, (size_t)n});
            }
        }
        off += 16 + (size_t)n + DIGEST;
    }
    if (pending) {
        fprintf(stderr, "E7501: event %zu (%s): reconciliation required for request %.*s"
                        " before resuming, delivery unknown\n", events + 1, names[pending[1]],
                        DIGEST, (const char *)pending + 10);
        exit(REFUSAL);
    }
    if (child_path && off != size) refuse("recover torn parent before branching");
    journal_bytes = off;
    if (off != size && (ftruncate(tape.fd, (off_t)off) || lseek(tape.fd, 0, SEEK_END) < 0))
        refuse("cannot recover incomplete log");
}

static void resume_log(const char *path, span program) {
    struct stat st;
    int mode = child_path ? O_RDONLY : O_RDWR | O_CREAT;
    int fd = open(path, mode | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0600);
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
        st.st_nlink != 1 || (st.st_mode & 077) || flock(fd, LOCK_EX | LOCK_NB) ||
        fstat(fd, &st) || st.st_size > JOURNAL_LIMIT)
        refuse("expected a private unlocked durable log");
    tape.fd = fd;
    durable = 1;
    memcpy(program_id, program.data, DIGEST);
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
    size_t header = sizeof journal_magic - 1;
    /* No effect runs before the header is durable. Only complete an
     * interrupted creation if every surviving byte matches this program. */
    unsigned char expected[sizeof journal_magic - 1 + DIGEST];
    memcpy(expected, journal_magic, header);
    memcpy(expected + header, program.data, DIGEST);
    if (child_path) {
        if (size < sizeof expected || memcmp(raw, expected, header))
            refuse("invalid durable parent");
        memcpy(program_id, raw + header, DIGEST);
        child_program = program;
        parent_end = size;
    } else if (memcmp(raw, expected, size < sizeof expected ? size : sizeof expected)) {
        if (size >= sizeof expected && !memcmp(raw, expected, header))
            read_index(raw, size, sizeof expected, 1);
        refuse("durable program or library mismatch. Use --branch-from OLD --durable NEW");
    }
    if (size < sizeof expected) {
        PRISM_BOUNDARY("before-header");
        persist((span){expected + size, sizeof expected - size});
        if (prism_durable_sync(fd))
            refuse("log creation failed");
        journal_bytes = sizeof expected;
        PRISM_BOUNDARY("after-header");
    } else {
        parent_start = read_index(raw, size, sizeof expected, 0);
        resume_frames(raw, size, parent_start);
        /* The last complete receipt may have been written just before a kill. */
        if (!child_path && prism_durable_sync(fd)) refuse("log recovery sync failed");
    }
    if (child_path) {
        parent_log = raw;
    } else {
        free(raw);
        if (journal_bytes == sizeof expected) write_index();
    }
    committed = tape.size;
    tape.replay = committed != 0;
}

/* Called only at the first new request, after the entire saved prefix
 * matched. Never publish a partially copied journal under its final name. */
static void publish_branch(void) {
    size_t cap = strlen(child_path) + sizeof ".stage.XXXXXX";
    char *tmp = malloc(cap);
    if (!tmp) refuse("allocation failed");
    snprintf(tmp, cap, "%s.stage.XXXXXX", child_path);
    int parent = tape.fd;
    tape.fd = mkstemp(tmp);
    if (tape.fd < 0 || flock(tape.fd, LOCK_EX | LOCK_NB)) refuse("cannot stage branch");
    memcpy(program_id, child_program.data, DIGEST);
    persist((span){journal_magic, sizeof journal_magic - 1});
    persist(child_program);
    journal_bytes = sizeof journal_magic - 1 + DIGEST;
    write_index();
    size_t ordinal = 0;
    for (size_t off = parent_start; off < parent_end;) {
        size_t n = (size_t)integer((span){parent_log + off, 8});
        unsigned char *data = parent_log + off + 16;
        off += FRAME_OVERHEAD + n;
        if (data[0] == INTENT) continue;
        ++ordinal;
        if (external_write(data[0])) {
            unsigned char intent[INTENT_SIZE];
            intent_bytes(intent, ordinal, (span){data, request_length(data, n)});
            append_frame((span){intent, sizeof intent});
        }
        append_frame((span){data, n});
    }
    if (link(tmp, child_path)) {
        unlink(tmp);
        refuse("expected a fresh branch destination");
    }
    if (unlink(tmp) || close(parent)) refuse("cannot finish branch");
    free(tmp);
    free(parent_log);
    child_path = NULL;
}

static void request(enum operation op, span a, span b) {
    if (durable && tape.cursor == committed) {
        if (child_path) publish_branch();
        tape.replay = 0;
    }
    int hidden = private_inputs && (op == ARG || op == ENV || op == EXISTS || op == READ ||
                                    op == BYTES || op == INTEGER || op == LINE || op == ENTROPY);
    if (!tape.replay && (hidden || (op == ENV && credential(a)))) {
        if (durable || projection) refuse("cannot persist a credential");
        if (!private_suffix) private_suffix = tape.size;
    }
    ++tape.event;
    tape.current = op;
    unsigned char tag = op;
    if (tape.replay) {
        unsigned char got = *(const unsigned char *)take(1).data;
        if (tag != got) {
            fprintf(stderr, "E7501: event %zu: expected %s, observed %s\n", tape.event,
                    got <= WAIT_UNTIL ? names[got] : "unknown", names[op]);
            exit(REFUSAL);
        }
    } else
        put((span){&tag, 1});
    field(a);
    field(b);
    if (durable && !tape.replay && external_write(op)) begin_write();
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
        /* Derived writes and output can disclose the answer too. Nothing
         * past this boundary has left the in-memory tape. */
        if (private_suffix) {
            tape.size = private_suffix;
            request(REDACTED, empty, empty);
            answer(OK, empty);
            fprintf(stderr, "private input redacted with all subsequent events\n");
        }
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
    } else if (!strcmp(argv[1], "recover")) {
        if (argc < 7) refuse("missing recovery arguments");
        index_path = argv[4];
        old_index = argv[5];
        if (*argv[6]) child_path = argv[2];
        resume_log(child_path ? argv[6] : argv[2], program);
        memmove(argv + 4, argv + 7, (size_t)(argc - 6) * sizeof(*argv));
        argc -= 3;
    } else if (!strcmp(argv[1], "durable")) {
        resume_log(argv[2], program);
    } else if (!strcmp(argv[1], "record") || !strcmp(argv[1], "record-graph") ||
               !strcmp(argv[1], "record-private")) {
        private_inputs = !strcmp(argv[1], "record-private");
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
_Noreturn void prism_runtime_trap(void) {
    if (diagnostic) {
        end_read();
        answer(HALT, (span){message, message_size});
        fwrite(message, 1, message_size, stderr);
        free(message);
        seal();
        exit(1);
    }
    /* A deterministic guest trap has already emitted its diagnostic.
     * Preserve the terminal status and verify it again during replay. */
    terminal_exit(1);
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
    PRISM_BOUNDARY("before-input");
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
    PRISM_BOUNDARY("after-input");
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
long prism_prim_wait_until(long deadline, long queue) {
    unsigned char b[8];
    request(WAIT_UNTIL, number(b, deadline), text(queue));
    if (tape.replay) return integer(response(NULL));
    PRISM_BOUNDARY("before-wait");
    long wake = wait_for_deadline(deadline, live_wall);
    PRISM_BOUNDARY("after-wait");
    answer(OK, number(b, wake));
    return wake;
}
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
    PRISM_BOUNDARY("after-write");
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
    PRISM_BOUNDARY("after-write");
    answer(OK, empty);
    return result;
}
static int emit_output(void) { return !timeline && !(durable && tape.replay); }
static void flush_output(FILE *stream) {
    if (durable) {
        PRISM_BOUNDARY("before-flush");
        if (fflush(stream) || ferror(stream))
            refuse("stream flush failed");
        PRISM_BOUNDARY("after-write");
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
long prism_exit(long code) { terminal_exit(code); }
static _Noreturn void terminal_exit(long code) {
    unsigned char b[8];
    unit(EXIT, number(b, code), empty);
    int status = timeline ? 0 : (int)code;
    seal();
    exit(status);
}
