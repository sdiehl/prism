/* POSIX operations missing from the predecessor's Filesystem capability.
 * Policy, journal validation and recovery live in Prism. */
#if defined(__linux__)
#define _XOPEN_SOURCE 700
#endif
#include <errno.h>
#include <fcntl.h>
#include <ftw.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/file.h>
#include <unistd.h>
#include "durable_sync.h"
#include <time.h>

static _Noreturn void fail(const char *name) {
    perror(name);
    exit(1);
}

static int flush(const char *name, const struct stat *st, int kind, struct FTW *walk) {
    (void)walk;
    if (kind != FTW_DP && (kind != FTW_F || !S_ISREG(st->st_mode))) {
        errno = EINVAL;
        fail(name);
    }
    int fd = open(name, O_RDONLY | O_NOFOLLOW);
    if (fd < 0 || prism_durable_sync(fd) || close(fd)) fail(name);
    return 0;
}

/* Pin the directory before any visible mutation. In particular a symlink
 * refusal must leave both the old file and its replacement untouched. */
static int open_parent(char *file, const char **leaf) {
    char *slash = strrchr(file, '/');
    *leaf = slash ? slash + 1 : file;
    if (slash) *slash = 0;
    const char *path = !slash ? "." : *file ? file : "/";
    int dir = open(path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(path);
    return dir;
}

static void sync_parent(int dir, const char *message) {
    if (prism_durable_sync(dir) || close(dir)) fail(message);
}

static void replace_file(char *stage, char *dest) {
    const char *from, *to;
    int dst = open_parent(dest, &to);
    int src = open_parent(stage, &from);
    int fd = openat(src, from, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    struct stat st;
    if (fd < 0 || fstat(fd, &st)) fail(from);
    if (!S_ISREG(st.st_mode)) {
        errno = EINVAL;
        fail(from);
    }
    if (fstatat(dst, to, &st, AT_SYMLINK_NOFOLLOW) == 0) {
        if (!S_ISREG(st.st_mode)) {
            errno = EINVAL;
            fail(to);
        }
        if (fchmod(fd, st.st_mode & 0777)) fail(from);
    } else if (errno != ENOENT) fail(to);
    if (prism_durable_sync(fd) || close(fd)) fail(from);
    if (renameat(src, from, dst, to)) fail(to);
    close(src);
    sync_parent(dst, "replacement committed, durability uncertain");
}

/* Open relative to a pinned directory. Never follow a sidecar's links. */
static int beneath_fd(int dir, char *path, int *parent_fd, char **leaf, int read_link) {
    for (;;) {
        char *sep = strchr(path, '/');
        if (sep) *sep = '\0';
        if (!*path || !strcmp(path, "..") || !strcmp(path, ".")) {
            errno = EINVAL;
            fail("unsafe relative path");
        }
        if (!sep) break;
        int next = openat(dir, path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
        if (next < 0) fail(path);
        close(dir);
        dir = next;
        path = sep + 1;
    }
    /* Draft comparison can read an unchanged linked module. All parent
     * components, witnesses and projection destinations remain no-follow. */
    int fd = openat(dir, path, O_RDONLY | O_NONBLOCK | (read_link ? 0 : O_NOFOLLOW));
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode)) fail(path);
    *parent_fd = dir;
    *leaf = path;
    return fd;
}

static int beneath(const char *base, char *path, int *parent_fd, char **leaf) {
    int dir = open(base, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(base);
    return beneath_fd(dir, path, parent_fd, leaf, 0);
}

/* Report file identity alongside age. A replacement made between the
 * inventory and a sweep must survive even a zero-day collection. */
static size_t base_length;
static time_t cutoff;

static void stamp(char *out, const struct stat *st) {
    snprintf(out, 128, "%llu:%llu:%lld:%lld", (unsigned long long)st->st_dev,
             (unsigned long long)st->st_ino, (long long)st->st_mtime,
             (long long)st->st_size);
}

static int inventory(const char *file, const struct stat *st, int kind, struct FTW *walk) {
    (void)walk;
    if (kind == FTW_D) return 0;
    const char *path = file + base_length;
    if (kind != FTW_F || !S_ISREG(st->st_mode) || strpbrk(path, "\n\r\t")) {
        errno = EINVAL;
        fail(file);
    }
    char id[128];
    stamp(id, st);
    printf("%s\t%s\t%lld\t%s\n", path, id, (long long)st->st_size,
           st->st_mtime < cutoff ? "old" : "fresh");
    return 0;
}

static void census(const char *root, const char *days) {
    long n = strtol(days, NULL, 10);
    if (n < 0 || n > 365000) exit(2);
    cutoff = time(NULL) - n * 86400L;
    base_length = strlen(root) + 1;
    const char *layers[] = {"queries", "objects", "meta", "index"};
    for (size_t i = 0; i < sizeof layers / sizeof layers[0]; ++i) {
        char path[4096];
        if (snprintf(path, sizeof path, "%s/%s", root, layers[i]) >= (int)sizeof path) exit(2);
        struct stat st;
        if (lstat(path, &st)) {
            if (errno == ENOENT) continue;
            fail(path);
        }
        if (!S_ISDIR(st.st_mode) || nftw(path, inventory, 16, FTW_PHYS)) fail(path);
    }
}

static void lock_writer_path(const char *index_path, int inherit, int session) {
    /* Rust writers use flock on this same inode. Inherit the descriptor
     * through exec so even SIGKILL releases the lock without unlinking it. */
    int dir = open(index_path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(index_path);
    int lock = openat(dir, "lock", O_WRONLY | O_CREAT | O_NOFOLLOW | (inherit ? 0 : O_CLOEXEC), 0600);
    if (lock < 0) fail("open store lock");
    /* A child completing an interrupted projection can still own the
     * inherited lock. Allow it to finish before replaying the journal. */
    const struct timespec pause = {0, 50000000};
    int attempts = session ? 200 : 0;
    while (flock(lock, inherit == 2 ? LOCK_EX : LOCK_EX | LOCK_NB)) {
        if (errno == EINTR) continue;
        if (errno != EWOULDBLOCK || !attempts--) fail("store writer lock");
        nanosleep(&pause, NULL);
    }
    close(dir);
    umask(077);
    if (setenv("PRISM_LOCKED_INDEX", index_path, 1)) fail("store writer");
}

void prism_lock_store(const char *index_path, int inherit) {
    lock_writer_path(index_path, inherit, 0);
}

/* Walk an output path relative to pinned directories. Missing components
 * are harmless during preflight. The write pass opens them again and never
 * truncates, replaces or follows an existing entry. */
static int checkout_dir(int parent, const char *path, int create) {
    int dir;
    if (parent >= 0) dir = dup(parent);
    else {
#if defined(__APPLE__)
        /* The system aliases /tmp and /var point into /private. */
        if (!strncmp(path, "/tmp/", 5) || !strncmp(path, "/var/", 5)) {
            dir = open("/private", O_RDONLY | O_DIRECTORY);
            ++path;
        } else
#endif
        dir = open(*path == '/' ? "/" : ".", O_RDONLY | O_DIRECTORY);
    }
    if (dir < 0) fail(path);
    char *parts = strdup(path), *save = NULL;
    if (!parts) fail(path);
    for (char *part = strtok_r(parts, "/", &save); part; part = strtok_r(NULL, "/", &save)) {
        if (!strcmp(part, ".")) continue;
        if (parent >= 0 && !strcmp(part, "..")) {
            errno = EINVAL;
            fail("invalid source path");
        }
        if (create && mkdirat(dir, part, 0755) && errno != EEXIST) fail(path);
        int child = openat(dir, part, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
        if (child < 0 && (create || errno != ENOENT)) fail(path);
        close(dir);
        dir = child;
        if (dir < 0) break;
    }
    free(parts);
    return dir;
}

enum { file_chunk = 16384 };

static void checkout_member(int root, const char *stage, const char *name, int create) {
    char *path = strdup(name);
    if (!path) fail(name);
    char *slash = strrchr(path, '/');
    if (slash) *slash = 0;
    const char *leaf = slash ? slash + 1 : path;
    int dir = checkout_dir(root, slash ? path : ".", create);
    if (dir >= 0 && !create) {
        struct stat st;
        if (!fstatat(dir, leaf, &st, AT_SYMLINK_NOFOLLOW)) {
            errno = EEXIST;
            fail(name);
        }
        if (errno != ENOENT) fail(name);
    } else if (create) {
        int srcdir;
        char *srcname = strdup(name), *srcleaf;
        if (!srcname) fail(name);
        int in = beneath(stage, srcname, &srcdir, &srcleaf);
        int out = openat(dir, leaf, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0644);
        if (out < 0) fail(name);
        char buf[file_chunk];
        ssize_t n;
        while ((n = read(in, buf, sizeof buf)) > 0) {
            ssize_t pos = 0;
            while (pos < n) {
                ssize_t sent = write(out, buf + pos, (size_t)(n - pos));
                if (sent <= 0) fail(name);
                pos += sent;
            }
        }
        if (n < 0 || close(in) || close(out) || close(srcdir)) fail(name);
        free(srcname);
    }
    if (dir >= 0) close(dir);
    free(path);
}

static int checkout_files(const char *stage, const char *dest, int count, char **names) {
    if (!*dest) return 2;
    for (int create = 0; create <= 1; ++create) {
        int root = checkout_dir(-1, dest, create);
        if (root < 0) continue;
        for (int i = 0; i < count; ++i) checkout_member(root, stage, names[i], create);
        close(root);
    }
    return 0;
}

/* HEAD remains a pair of digests, separated by a space and terminated by LF. */
enum { width = 64, pair = width * 2 + 2 };
static const char digest_chars[] = "0123456789abcdef";

static int digest_name(const char *text) {
    return strlen(text) == width && strspn(text, digest_chars) == width;
}

/* The store lock excludes other publishers, not a user's editor. Compare
 * the private snapshot with regular files below the working directory as
 * late as possible. Neither tree is modified. */
static int same_source(const char *snapshot, const char *name, int draft) {
    char *a = strdup(name), *b = strdup(name), *leaf;
    int left, right;
    if (!a || !b) fail("source path");
    int saved = beneath(snapshot, a, &left, &leaf);
    int cwd = open(".", O_RDONLY | O_DIRECTORY);
    if (cwd < 0) fail("checkout");
    int live = beneath_fd(cwd, b, &right, &leaf, draft);
    char expected[file_chunk], actual[file_chunk];
    int same = 0;
    for (;;) {
        ssize_t n = read(saved, expected, sizeof expected);
        ssize_t m = read(live, actual, sizeof actual);
        if (n < 0 || m < 0) fail(name);
        if (n != m || memcmp(expected, actual, (size_t)n)) break;
        if (!n) { same = 1; break; }
    }
    close(saved);
    close(live);
    close(left);
    close(right);
    free(a);
    free(b);
    return same;
}

/* Only one writer can own these two names. A killed writer leaves at
 * most one of each. Never scan or delete a candidate generation. */
static void discard_stage(int dir, const char *name) {
    if (unlinkat(dir, name, 0) && errno != ENOENT) fail(name);
}

static void stage_record(int dir, const char *name, const char *record, size_t size) {
    int fd = openat(dir, name, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
    if (fd < 0 || write(fd, record, size) != (ssize_t)size ||
        prism_durable_sync(fd) || close(fd)) fail(name);
}

/* A continuation can use an unprojected checkout only if it matches
 * what this head saw at publication. Check the receipt under the lock. */
static int recorded_checkout(int dir, const char *base, const char *stamp) {
    char name[sizeof ".checkout-" + width], saved[width + 1];
    snprintf(name, sizeof name, ".checkout-%s", base);
    int fd = openat(dir, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return 0;
    ssize_t n = read(fd, saved, sizeof saved);
    close(fd);
    return n == width && !memcmp(saved, stamp, width);
}

static int advance_project(const char *store, const char *base, const char *next,
                           const char *stamp, const char *snapshot, int count, char **names,
                           int continuation, int draft) {
    if (!digest_name(base) || !digest_name(next) || !strcmp(base, next) ||
        (stamp && !digest_name(stamp))) return 2;
    prism_lock_store(store, 0);
    int dir = open(store, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(store);
    discard_stage(dir, ".next-head");
    discard_stage(dir, ".next-checkout");
    char record[pair + 1];
    int fd = openat(dir, "HEAD", O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    int has_head = fd >= 0;
    if (has_head) {
        ssize_t n = read(fd, record, sizeof record);
        if (n < 0 || close(fd)) fail("read project head");
        if (n != pair || record[width] != ' ' || record[pair - 1] != '\n' ||
            strspn(record, digest_chars) != width ||
            memcmp(record + width + 1, base, width) ||
            (!stamp && memcmp(record, next, width))) {
            fputs("stale project head\n", stderr);
            close(dir);
            return 1;
        }
    } else if (errno != ENOENT || !stamp) fail("project head");
    if (continuation && (!has_head || !recorded_checkout(dir, base, stamp))) {
        fputs("working source conflict in project\n", stderr);
        close(dir);
        return 1;
    }
    if (snprintf(record, sizeof record, "%s %s\n", base, next) != pair) return 2;
    stage_record(dir, ".next-head", record, pair);
    if (stamp) {
        char receipt[sizeof ".checkout-" + width];
        snprintf(receipt, sizeof receipt, ".checkout-%s", next);
        stage_record(dir, ".next-checkout", stamp, width);
        for (int i = 0; i < count; i++) {
            if (!same_source(snapshot, names[i], draft)) {
                fprintf(stderr, "working source conflict in %s\n", names[i]);
                discard_stage(dir, ".next-head");
                discard_stage(dir, ".next-checkout");
                close(dir);
                return 1;
            }
        }
        if (renameat(dir, ".next-checkout", dir, receipt) || prism_durable_sync(dir))
            fail("record working checkout");
    }
    if (renameat(dir, ".next-head", dir, "HEAD")) fail("publish project head");
    sync_parent(dir, "project published, durability uncertain");
    return 0;
}


/* A draft owns one private directory for its whole lifetime. */
void prism_lock_draft(const char *dir, int inherit) {
    if (mkdir(dir, 0700) && errno != EEXIST) fail(dir);
    struct stat st;
    if (lstat(dir, &st) || !S_ISDIR(st.st_mode) || st.st_uid != getuid()) {
        errno = EINVAL;
        fail(dir);
    }
    mode_t previous = umask(077);
    lock_writer_path(dir, inherit, 1);
    umask(previous);
}

static void move_new(char *src, char *dst) {
    const char *from, *to;
    int a = open_parent(src, &from), b = open_parent(dst, &to);
    struct stat st;
    if (!fstatat(b, to, &st, AT_SYMLINK_NOFOLLOW) || errno != ENOENT) {
        errno = EEXIST;
        fail(to);
    }
    if (renameat(a, from, b, to)) fail(to);
    sync_parent(a, "source directory sync");
    sync_parent(b, "destination directory sync");
}

int main(int argc, char **argv) {
    if (argc == 6 && !strcmp(argv[1], "draft-lock")) {
        prism_lock_draft(argv[4], 1);
        execv(argv[2], argv + 2);
        fail(argv[2]);
    }
    if (argc >= 4 && !strcmp(argv[1], "wait-lock")) {
        mode_t previous = umask(077);
        prism_lock_store(argv[2], 2);
        umask(previous);
        execv(argv[3], argv + 3);
        fail(argv[3]);
    }
    if (argc == 4 && !strcmp(argv[1], "move")) {
        move_new(argv[2], argv[3]);
        return 0;
    }
    if (argc == 4 && !strcmp(argv[1], "witness")) {
        int root = checkout_dir(-1, argv[2], 0);
        if (root < 0) fail(argv[2]);
        int dir;
        char *leaf;
        int fd = beneath_fd(root, argv[3], &dir, &leaf, 0);
        close(fd);
        close(dir);
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "checkout"))
        return checkout_files(argv[2], argv[3], argc - 4, argv + 4);
    if (argc >= 8 && (!strcmp(argv[1], "publish") || !strcmp(argv[1], "continue") ||
                      !strcmp(argv[1], "draft-publish")))
        return advance_project(argv[2], argv[3], argv[4], argv[5], argv[6], argc - 7, argv + 7,
                               !strcmp(argv[1], "continue"), !strcmp(argv[1], "draft-publish"));
    if (argc == 5 && !strcmp(argv[1], "rollback"))
        return advance_project(argv[2], argv[3], argv[4], NULL, NULL, 0, NULL, 0, 0);
    if (argc == 4 && !strcmp(argv[1], "inventory")) {
        census(argv[2], argv[3]);
        return fflush(stdout) != 0;
    }
    if (argc >= 5 && argc % 2 && !strcmp(argv[1], "sweep")) {
        for (int i = 3; i < argc; i += 2) {
            int dir;
            char *leaf, id[128];
            if (strncmp(argv[i], "objects/", 8) && strncmp(argv[i], "meta/", 5)
                && strncmp(argv[i], "queries/", 8)) return 2;
            int fd = beneath(argv[2], argv[i], &dir, &leaf);
            struct stat st;
            if (fstat(fd, &st)) fail(leaf);
            stamp(id, &st);
            if (strcmp(id, argv[i+1])) return 1;
            if (unlinkat(dir, leaf, 0)) fail(leaf);
            close(fd);
            close(dir);
        }
        return 0;
    }
    if (argc == 4 && !strcmp(argv[1], "regular")) {
        int dir;
        char *leaf;
        int fd = beneath(argv[2], argv[3], &dir, &leaf);
        char buf[file_chunk];
        ssize_t n;
        while ((n = read(fd, buf, sizeof buf)) > 0)
            if (fwrite(buf, 1, n, stdout) != (size_t)n) fail(leaf);
        if (n < 0 || fflush(stdout)) fail(leaf);
        return 0;
    }
    if (argc == 4 && !strcmp(argv[1], "replace")) {
        replace_file(argv[2], argv[3]);
        return 0;
    }
    if (argc == 3 && !strcmp(argv[1], "forget")) {
        const char *leaf;
        int dir = open_parent(argv[2], &leaf);
        if (unlinkat(dir, leaf, 0)) fail(leaf);
        sync_parent(dir, "removal committed, durability uncertain");
        return 0;
    }
    if (argc == 3 && !strcmp(argv[1], "sync-parent")) {
        const char *leaf;
        sync_parent(open_parent(argv[2], &leaf), "generation committed, durability uncertain");
        return 0;
    }
    if (argc >= 3 && !strcmp(argv[1], "sync")) {
        for (int i = 2; i < argc; ++i) {
            struct stat st;
            if (lstat(argv[i], &st)) fail(argv[i]);
            if (S_ISDIR(st.st_mode)) {
                if (nftw(argv[i], flush, 16, FTW_DEPTH | FTW_PHYS)) fail(argv[i]);
            } else {
                flush(argv[i], &st, FTW_F, NULL);
            }
            const char *leaf;
            sync_parent(open_parent(argv[i], &leaf), argv[i]);
        }
        return 0;
    }
    if (argc < 4 || strcmp(argv[1], "lock")) return 2;
    prism_lock_store(argv[2], 1);
    execv(argv[3], argv + 3);
    fail(argv[3]);
}
