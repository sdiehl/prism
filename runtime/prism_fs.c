/* Files and directories: the Unix boundary under the `Fs` capability.
 *
 * One call performs one operation and answers a code, one line of why a
 * refusal happened, and the operation's bytes. Nothing is spawned and no path
 * is ever read as anything but a path. Symbolic links are reported and never
 * followed by `inspect`, by the kinds `list` answers, or by `remove`.
 *
 * Every choice a host could make differently is made here explicitly, so the
 * same request gets the same answer on every platform: a refusal's line comes
 * from the table below and never from the host's own message, and the names a
 * directory holds are answered unsorted for the caller to order.
 *
 * The codes are the wire to `fs_host_error` in Filesystem.pr:
 *
 *   0 ok   1 refused   71 missing   72 not a directory   73 is a directory
 *   74 unreadable
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE                                                                                \
    1 /* NOLINT(bugprone-reserved-identifier,cert-dcl37-c,cert-dcl51-cpp): the standard glibc      \
         feature-test macro */
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1 /* NOLINT(bugprone-reserved-identifier,cert-dcl37-c,cert-dcl51-cpp) */
#endif
#include "prism_fs.h"
#include "prism_buffer.h"
#include "prism_mem.h"
#include "prism_string.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#if defined(__linux__) && !defined(__GLIBC__)
#include <sys/syscall.h>
#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE 1u /* the kernel's value, from linux/fs.h */
#endif
#endif

#define PRISM_FS_OK 0
#define PRISM_FS_REFUSED 1
#define PRISM_FS_MISSING 71
#define PRISM_FS_NOT_DIRECTORY 72
#define PRISM_FS_IS_DIRECTORY 73
#define PRISM_FS_UNREADABLE 74

/* The operations, in `fs_op` order. */
#define PRISM_FS_INSPECT 0u
#define PRISM_FS_LIST 1u
#define PRISM_FS_READ 2u
#define PRISM_FS_MAKE 3u
#define PRISM_FS_REMOVE 4u
#define PRISM_FS_MOVE 5u
#define PRISM_FS_FRESH 6u

#define PRISM_FS_VERSION 1u
#define PRISM_FS_MAX_ARGS 2u
#define PRISM_FS_DIR_MODE 0777
#define PRISM_FS_CHUNK 65536u
#define PRISM_FS_SIZE_DIGITS 24
#define PRISM_FS_FRESH_SUFFIX ".XXXXXXXX"

typedef struct {
    unsigned char *data;
    size_t len;
    size_t cap;
    int lost; /* an allocation failed; the answer is a refusal */
} prism_fs_bytes;

static void prism_fs_put(prism_fs_bytes *b, const void *src, size_t n) {
    if (n == 0 || b->lost) return;
    if (b->len + n > b->cap) {
        size_t cap = b->cap ? b->cap : 256;
        while (cap < b->len + n) cap *= 2;
        unsigned char *grown = (unsigned char *)realloc(b->data, cap);
        if (grown == NULL) {
            b->lost = 1;
            return;
        }
        b->data = grown;
        b->cap = cap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
}

static void prism_fs_put_uv(prism_fs_bytes *b, uint64_t n) {
    unsigned char tmp[10];
    size_t k = 0;
    while (n >= 0x80) {
        tmp[k++] = (unsigned char)((n & 0x7f) | 0x80);
        n >>= 7;
    }
    tmp[k++] = (unsigned char)n;
    prism_fs_put(b, tmp, k);
}

typedef struct {
    const unsigned char *p;
    size_t len;
    size_t at;
    int bad;
} prism_fs_reader;

static uint64_t prism_fs_uv(prism_fs_reader *r) {
    uint64_t v = 0;
    for (unsigned shift = 0; shift < 64; shift += 7) {
        if (r->at >= r->len) break;
        unsigned char byte = r->p[r->at++];
        v |= (uint64_t)(byte & 0x7f) << shift;
        if (byte < 0x80) return v;
    }
    r->bad = 1;
    return 0;
}

/* A path is copied out NUL-terminated; one with an interior NUL is refused. */
static char *prism_fs_text(prism_fs_reader *r) {
    uint64_t want = prism_fs_uv(r);
    if (r->bad || want > r->len - r->at) {
        r->bad = 1;
        return NULL;
    }
    const unsigned char *s = r->p + r->at;
    size_t n = (size_t)want;
    r->at += n;
    char *out = memchr(s, 0, n) == NULL ? (char *)malloc(n + 1) : NULL;
    if (out == NULL) {
        r->bad = 1;
        return NULL;
    }
    memcpy(out, s, n);
    out[n] = '\0';
    return out;
}

/* What one operation answers. `why` is a literal from the table below. */
typedef struct {
    int code;
    const char *why;
    prism_fs_bytes out;
} prism_fs_answer;

static const char *prism_fs_why(int e) {
    switch (e) {
    case EACCES:
    case EPERM: return "permission denied";
    case ENOENT: return "no such file or directory";
    case ENOTDIR: return "not a directory";
    case EISDIR: return "is a directory";
    case EEXIST: return "file exists";
    case ENOTEMPTY: return "directory not empty";
    case EXDEV: return "not on the same filesystem";
    case EROFS: return "read-only filesystem";
    case ENOSPC: return "no space left on device";
    case ENAMETOOLONG: return "name too long";
    case EBUSY: return "resource busy";
    case EINVAL: return "invalid argument";
    case ENOMEM: return "out of memory";
    default: return "the host refused";
    }
}

static void prism_fs_refuse(prism_fs_answer *a, int e) {
    a->code = PRISM_FS_REFUSED;
    a->why = prism_fs_why(e);
}

static unsigned char prism_fs_kind(mode_t mode) {
    if (S_ISLNK(mode)) return 'l';
    if (S_ISDIR(mode)) return 'd';
    if (S_ISREG(mode)) return 'f';
    return 'o';
}

/* Is `path` a directory, following a link to one? Otherwise the code that
 * names what is there instead. */
static int prism_fs_directory(const char *path, prism_fs_answer *a) {
    struct stat st;
    if (stat(path, &st) == 0) return S_ISDIR(st.st_mode) ? PRISM_FS_OK : PRISM_FS_NOT_DIRECTORY;
    if (errno != ENOENT && errno != ENOTDIR) {
        prism_fs_refuse(a, errno);
        return a->code;
    }
    if (lstat(path, &st) == 0) return PRISM_FS_NOT_DIRECTORY;
    if (errno == ENOENT || errno == ENOTDIR) return PRISM_FS_MISSING;
    prism_fs_refuse(a, errno);
    return a->code;
}

/* The kind byte, and for a regular file its size in decimal. Nothing there is
 * an empty answer, not a refusal. */
static void prism_fs_inspect(const char *path, prism_fs_answer *a) {
    struct stat st;
    if (lstat(path, &st) != 0) {
        if (errno != ENOENT && errno != ENOTDIR) prism_fs_refuse(a, errno);
        return;
    }
    unsigned char kind = prism_fs_kind(st.st_mode);
    prism_fs_put(&a->out, &kind, 1);
    if (kind == 'f') {
        char digits[PRISM_FS_SIZE_DIGITS];
        int n = snprintf(digits, sizeof digits, "%lld", (long long)st.st_size);
        if (n > 0) prism_fs_put(&a->out, digits, (size_t)n);
    }
}

/* One record per name: the kind byte, the name, a NUL. A name that vanishes
 * between the read and the look is left out. */
static void prism_fs_list(const char *path, prism_fs_answer *a) {
    a->code = prism_fs_directory(path, a);
    if (a->code != PRISM_FS_OK) return;
    DIR *d = opendir(path);
    int fd = d == NULL ? -1 : dirfd(d);
    if (fd < 0) {
        prism_fs_refuse(a, errno);
        if (d != NULL) closedir(d);
        return;
    }
    for (;;) {
        errno = 0;
        const struct dirent *e = readdir(d); /* NOLINT(concurrency-mt-unsafe): d is ours alone */
        if (e == NULL) {
            if (errno != 0) prism_fs_refuse(a, errno);
            break;
        }
        const char *name = e->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        struct stat st;
        if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
            if (errno == ENOENT) continue;
            prism_fs_refuse(a, errno);
            break;
        }
        unsigned char kind = prism_fs_kind(st.st_mode);
        prism_fs_put(&a->out, &kind, 1);
        prism_fs_put(&a->out, name, strlen(name) + 1);
    }
    closedir(d);
}

static void prism_fs_read(const char *path, prism_fs_answer *a) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        if (errno == ENOENT || errno == ENOTDIR) {
            a->code = PRISM_FS_MISSING;
        } else if (errno == EACCES || errno == EPERM) {
            a->code = PRISM_FS_UNREADABLE;
        } else {
            prism_fs_refuse(a, errno);
        }
        return;
    }
    struct stat st;
    if (fstat(fd, &st) == 0 && S_ISDIR(st.st_mode)) {
        a->code = PRISM_FS_IS_DIRECTORY;
        close(fd);
        return;
    }
    unsigned char *chunk = (unsigned char *)malloc(PRISM_FS_CHUNK);
    for (;;) {
        ssize_t got = chunk == NULL ? -1 : read(fd, chunk, PRISM_FS_CHUNK);
        if (got > 0) {
            prism_fs_put(&a->out, chunk, (size_t)got);
        } else if (got == 0) {
            break;
        } else if (chunk == NULL || errno != EINTR) {
            prism_fs_refuse(a, chunk == NULL ? ENOMEM : errno);
            break;
        }
    }
    free(chunk);
    close(fd);
}

/* The directory and every missing parent, one prefix at a time. */
static void prism_fs_make(char *path, prism_fs_answer *a) {
    struct stat st;
    if (stat(path, &st) == 0) {
        if (!S_ISDIR(st.st_mode)) a->code = PRISM_FS_NOT_DIRECTORY;
        return;
    }
    size_t n = strlen(path);
    for (size_t i = 1; i <= n; i++) {
        if (path[i] != '/' && path[i] != '\0') continue;
        char held = path[i];
        path[i] = '\0';
        int failed = mkdir(path, PRISM_FS_DIR_MODE) != 0 && errno != EEXIST;
        int e = errno;
        path[i] = held;
        if (failed) {
            prism_fs_refuse(a, e);
            return;
        }
    }
    a->code = prism_fs_directory(path, a);
}

/* Keep each parent open while traversing a child. Its readdir name stays
 * valid until the next read of that parent, so no path has to be rebuilt. */
typedef struct prism_fs_frame {
    DIR *dir;
    const char *name;
    struct prism_fs_frame *parent;
} prism_fs_frame;

/* Try the removal itself first. Only descend into a nonempty directory,
 * opening it relative to the parent without following a replacement link. */
static int prism_fs_drop(prism_fs_frame **stack, const char *name) {
    int parent = *stack == NULL ? AT_FDCWD : dirfd((*stack)->dir);
    if (parent == -1) return errno;
    if (unlinkat(parent, name, AT_REMOVEDIR) == 0 || errno == ENOENT) return 0;
    if (errno == ENOTDIR) {
        if (unlinkat(parent, name, 0) == 0 || errno == ENOENT) return 0;
        return errno;
    }
    if (errno != ENOTEMPTY && errno != EEXIST) return errno;
    int fd = openat(parent, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return errno == ENOENT ? 0 : errno;
    DIR *dir = fdopendir(fd);
    if (dir == NULL) {
        int failure = errno;
        close(fd);
        return failure;
    }
    prism_fs_frame *frame = (prism_fs_frame *)malloc(sizeof *frame);
    if (frame == NULL) {
        closedir(dir);
        return ENOMEM;
    }
    *frame = (prism_fs_frame){dir, name, *stack};
    *stack = frame;
    return 0;
}

static void prism_fs_remove(const char *path, prism_fs_answer *a) {
    prism_fs_frame *stack = NULL;
    int failed = prism_fs_drop(&stack, path);
    while (stack != NULL) {
        if (failed == 0) {
            errno = 0;
            const struct dirent *entry =
                readdir(stack->dir); /* NOLINT(concurrency-mt-unsafe): private stream */
            if (entry != NULL) {
                const char *name = entry->d_name;
                if (strcmp(name, ".") != 0 && strcmp(name, "..") != 0)
                    failed = prism_fs_drop(&stack, name);
                continue;
            }
            failed = errno;
        }
        prism_fs_frame *done = stack;
        stack = done->parent;
        const char *name = done->name;
        closedir(done->dir);
        free(done);
        if (failed == 0) failed = prism_fs_drop(&stack, name);
    }
    if (failed != 0) prism_fs_refuse(a, failed);
}

/* A file rename cannot replace a directory. For a directory source require
 * an absent target atomically, since plain rename can replace an empty one. */
static int prism_fs_rename(const char *from, const char *to, int directory) {
    if (!directory) return renameat(AT_FDCWD, from, AT_FDCWD, to);
#if defined(__APPLE__)
    return renameatx_np(AT_FDCWD, from, AT_FDCWD, to, RENAME_EXCL);
#elif defined(__GLIBC__)
    return renameat2(AT_FDCWD, from, AT_FDCWD, to, RENAME_NOREPLACE);
#elif defined(__linux__)
    /* Not every musl release wraps this call, so make it directly. */
    return (int)syscall(SYS_renameat2, AT_FDCWD, from, AT_FDCWD, to, RENAME_NOREPLACE);
#else
    errno = ENOTSUP;
    return -1;
#endif
}

static void prism_fs_move(const char *from, const char *to, prism_fs_answer *a) {
    struct stat src;
    struct stat dst;
    if (fstatat(AT_FDCWD, from, &src, AT_SYMLINK_NOFOLLOW) != 0) {
        if (errno == ENOENT || errno == ENOTDIR)
            a->code = PRISM_FS_MISSING;
        else
            prism_fs_refuse(a, errno);
    } else if (fstatat(AT_FDCWD, to, &dst, 0) == 0 && S_ISDIR(dst.st_mode)) {
        a->code = PRISM_FS_IS_DIRECTORY;
    } else if (prism_fs_rename(from, to, S_ISDIR(src.st_mode)) != 0) {
        int failure = errno;
        if (failure == EISDIR || (failure == EEXIST && prism_fs_directory(to, a) == PRISM_FS_OK))
            a->code = PRISM_FS_IS_DIRECTORY;
        else
            prism_fs_refuse(a, failure == EEXIST ? ENOTDIR : failure);
    }
}

/* A directory that did not exist before the call; the answer is its path. */
static void prism_fs_fresh(const char *dir, const char *prefix, prism_fs_answer *a) {
    a->code = prism_fs_directory(dir, a);
    if (a->code != PRISM_FS_OK) return;
    size_t size = strlen(dir) + 1 + strlen(prefix) + sizeof PRISM_FS_FRESH_SUFFIX;
    char *made = (char *)malloc(size);
    if (made == NULL) {
        prism_fs_refuse(a, ENOMEM);
        return;
    }
    int written = snprintf(made, size, "%s/%s" PRISM_FS_FRESH_SUFFIX, dir, prefix);
    if (written < 0 || (size_t)written >= size) {
        prism_fs_refuse(a, ENAMETOOLONG);
    } else if (mkdtemp(made) == NULL) {
        prism_fs_refuse(a, errno);
    } else {
        prism_fs_put(&a->out, made, strlen(made));
    }
    free(made);
}

static void prism_fs_run(uint64_t op, uint64_t argc, char **argv, prism_fs_answer *a) {
    uint64_t want = op == PRISM_FS_MOVE || op == PRISM_FS_FRESH ? 2 : 1;
    if (op > PRISM_FS_FRESH || argc != want) {
        prism_fs_refuse(a, EINVAL);
    } else if (op == PRISM_FS_INSPECT) {
        prism_fs_inspect(argv[0], a);
    } else if (op == PRISM_FS_LIST) {
        prism_fs_list(argv[0], a);
    } else if (op == PRISM_FS_READ) {
        prism_fs_read(argv[0], a);
    } else if (op == PRISM_FS_MAKE) {
        prism_fs_make(argv[0], a);
    } else if (op == PRISM_FS_REMOVE) {
        prism_fs_remove(argv[0], a);
    } else if (op == PRISM_FS_MOVE) {
        prism_fs_move(argv[0], argv[1], a);
    } else {
        prism_fs_fresh(argv[0], argv[1], a);
    }
}

/* The request is the version, the operation, the path count and each path;
 * the response is the version, the code, the line of why and the bytes. */
long prism_prim_fs_call(long req) {
    prism_fs_reader r = {prism_buf_ptr(req), (size_t)prism_buf_len(req), 0, 0};
    char *argv[PRISM_FS_MAX_ARGS] = {NULL, NULL};
    uint64_t version = prism_fs_uv(&r);
    uint64_t op = prism_fs_uv(&r);
    uint64_t argc = prism_fs_uv(&r);
    if (version != PRISM_FS_VERSION || argc > PRISM_FS_MAX_ARGS) r.bad = 1;
    for (uint64_t i = 0; !r.bad && i < argc; i++) argv[i] = prism_fs_text(&r);

    prism_fs_answer a = {PRISM_FS_OK, "", {NULL, 0, 0, 0}};
    if (r.bad) {
        prism_fs_refuse(&a, EINVAL);
    } else {
        prism_fs_run(op, argc, argv, &a);
    }
    if (a.out.lost) prism_fs_refuse(&a, ENOMEM);

    prism_fs_bytes b = {NULL, 0, 0, 0};
    size_t why = strlen(a.why);
    size_t out = a.code == PRISM_FS_OK ? a.out.len : 0;
    prism_fs_put_uv(&b, PRISM_FS_VERSION);
    prism_fs_put_uv(&b, (uint64_t)a.code);
    prism_fs_put_uv(&b, why);
    prism_fs_put(&b, a.why, why);
    prism_fs_put_uv(&b, out);
    prism_fs_put(&b, a.out.data, out);
    long s = b.lost ? prism_str_lit("", 0) : prism_str_lit((const char *)b.data, (long)b.len);
    free(b.data);
    free(a.out.data);
    for (size_t i = 0; i < PRISM_FS_MAX_ARGS; i++) free(argv[i]);
    long buf = prism_buf_of_string(s);
    prism_rc_dec(s);
    return buf;
}
