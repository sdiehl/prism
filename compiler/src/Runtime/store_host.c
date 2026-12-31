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
static int beneath_fd(int dir, char *path, int *parent_fd, char **leaf) {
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
    int fd = openat(dir, path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode)) fail(path);
    *parent_fd = dir;
    *leaf = path;
    return fd;
}

static int beneath(const char *base, char *path, int *parent_fd, char **leaf) {
    int dir = open(base, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(base);
    return beneath_fd(dir, path, parent_fd, leaf);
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

void prism_lock_store(const char *index_path, int inherit) {
    /* Rust writers use flock on this same inode. Inherit the descriptor
     * through exec so even SIGKILL releases the lock without unlinking it. */
    int dir = open(index_path, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(index_path);
    int lock = openat(dir, "lock", O_WRONLY | O_CREAT | O_NOFOLLOW | (inherit ? 0 : O_CLOEXEC), 0600);
    if (lock < 0 || flock(lock, LOCK_EX | LOCK_NB)) fail("store writer lock");
    close(dir);
    umask(077);
    if (setenv("PRISM_LOCKED_INDEX", index_path, 1)) fail("store writer");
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
        char buf[16384];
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

/* A project ref is a pair of generation IDs. Verify and replace it under
 * the same writer lock. Only the ref changes, never a generation. */
static int advance_project(const char *store, const char *base, const char *next) {
    enum { width = 64, pair = width * 2 + 2 };
    const char *hex = "0123456789abcdef";
    if (strlen(base) != width || strlen(next) != width ||
        strspn(base, hex) != width || strspn(next, hex) != width) return 2;
    prism_lock_store(store, 0);
    int dir = open(store, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (dir < 0) fail(store);
    char record[pair + 1];
    int fd = openat(dir, "HEAD", O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd >= 0) {
        ssize_t n = read(fd, record, sizeof record);
        if (n < 0 || close(fd)) fail("read project head");
        if (n != pair || record[width] != ' ' || record[pair - 1] != '\n' ||
            memcmp(record + width + 1, base, width)) {
            fputs("stale project head\n", stderr);
            close(dir);
            return 1;
        }
    } else if (errno != ENOENT) fail("project head");
    char stage[64];
    snprintf(stage, sizeof stage, ".next-head-%ld", (long)getpid());
    fd = openat(dir, stage, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
    if (fd < 0 || snprintf(record, sizeof record, "%s %s\n", base, next) != pair ||
        write(fd, record, pair) != pair || prism_durable_sync(fd) || close(fd)) fail("stage project head");
    if (renameat(dir, stage, dir, "HEAD")) fail("publish project head");
    sync_parent(dir, "project published, durability uncertain");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 4 && !strcmp(argv[1], "witness")) {
        int root = checkout_dir(-1, argv[2], 0);
        if (root < 0) fail(argv[2]);
        int dir;
        char *leaf;
        int fd = beneath_fd(root, argv[3], &dir, &leaf);
        close(fd);
        close(dir);
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "checkout"))
        return checkout_files(argv[2], argv[3], argc - 4, argv + 4);
    if (argc == 5 && !strcmp(argv[1], "advance"))
        return advance_project(argv[2], argv[3], argv[4]);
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
        char buf[16384];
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
