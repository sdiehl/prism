// The compiler, frontend and interactive session share one Prism entry point.
// Expose embedded sources and link inputs to the existing filesystem APIs.
#ifdef __linux__
#define _XOPEN_SOURCE 700
#endif
#include <errno.h>
#include <fcntl.h>
#include <ftw.h>
#include <stdint.h>
#include <sys/file.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

int prism_runtime_main(int, char **);
int prism_store_main(int, char **);
void prism_lock_store(const char *, int);
void prism_lock_draft(const char *, int);

struct asset { const char *name; size_t offset, size; };
#include "assets.inc"

static void fail(const char *what) {
    perror(what);
    exit(1);
}

static const char *setting(const char *name, const char *fallback) {
    const char *v = getenv(name);
    return v && *v ? v : fallback;
}

static void join(char *out, const char *root, const char *name) {
    int n = snprintf(out, PATH_MAX, "%s/%s", root, name);
    if (n < 0 || n >= PATH_MAX) {
        errno = ENAMETOOLONG;
        fail(name);
    }
}

static int directories(char *path) {
    for (char *p = path + 1; ; ++p) {
        if (*p && *p != '/') continue;
        char c = *p;
        *p = 0;
        if (mkdir(path, 0700) && errno != EEXIST) {
            *p = c;
            return -1;
        }
        if (!c) return 0;
        *p = c;
    }
}

static int discard(const char *path, const struct stat *st, int type, struct FTW *walk) {
    (void)st; (void)type; (void)walk;
    return remove(path);
}

static void discard_tree(const char *path) {
    if (nftw(path, discard, 16, FTW_DEPTH | FTW_PHYS) && errno != ENOENT)
        fail(path);
}

// Only publish complete trees. A killed writer releases its lock in the
// kernel and the next invocation reclaims the one unfinished directory.
static const char *roles[] = {"bin/compiler", "bin/frontend", "bin/store-host", "bin/prism", NULL};

static void populate(const char *home, const char *self) {
    char path[PATH_MAX];
    for (const struct asset *a = files; a->name; ++a) {
        join(path, home, a->name);
        char *slash = strrchr(path, '/');
        *slash = 0;
        if (directories(path)) fail(path);
        *slash = '/';
        FILE *f = fopen(path, "wbx");
        if (!f || fwrite(data + a->offset, 1, a->size, f) != a->size || fclose(f))
            fail(path);
    }
    // Older bootstrap stages and store operations invoke these private roles.
    // Each name points back to this executable.
    join(path, home, "bin");
    if (mkdir(path, 0700)) fail(path);
    for (int i = 0; roles[i]; ++i) {
        join(path, home, roles[i]);
        if (symlink(self, path)) fail(path);
    }
}

static int private_dir(const char *path) {
    struct stat st;
    return !lstat(path, &st) && S_ISDIR(st.st_mode) &&
           st.st_uid == geteuid() && !(st.st_mode & 0077);
}

static void cache_root(char *root) {
    const char *base = setting("XDG_CACHE_HOME", "");
    const char *user = setting("HOME", "");
    if (*base == '/' || *user == '/') {
        if (*base == '/') join(root, base, "prism/embedded");
        else join(root, user, ".cache/prism/embedded");
        if ((private_dir(root) || (!directories(root) && private_dir(root))) &&
            !access(root, W_OK | X_OK)) return;
    }
    // A read-only home still permits a private per-user cache.
    char tmp[PATH_MAX], name[64];
    if (!realpath(setting("TMPDIR", "/tmp"), tmp)) fail("TMPDIR");
    snprintf(name, sizeof name, "prism-cache-%lu", (unsigned long)geteuid());
    join(root, tmp, name);
    if (mkdir(root, 0700) && errno != EEXIST) fail(root);
    if (!private_dir(root)) { errno = EACCES; fail(root); }
}

// Check the actual bytes before letting a cached library stand in for the
// embedded one. Check receipts use the executable itself as their identity.
static int matches(const char *home, const char *self) {
    if (!private_dir(home)) return 0;
    char path[PATH_MAX], target[PATH_MAX];
    for (int i = 0; roles[i]; ++i) {
        join(path, home, roles[i]);
        ssize_t n = readlink(path, target, sizeof target);
        if (n < 0 || (size_t)n != strlen(self) || memcmp(target, self, n)) return 0;
    }
    unsigned char buf[16384];
    for (const struct asset *a = files; a->name; ++a) {
        struct stat st;
        join(path, home, a->name);
        int fd = open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
        if (fd < 0) return 0;
        if (fstat(fd, &st) || !S_ISREG(st.st_mode) || (size_t)st.st_size != a->size) {
            close(fd);
            return 0;
        }
        size_t pos = 0;
        while (pos < a->size) {
            ssize_t n = read(fd, buf, sizeof buf);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0 || (size_t)n > a->size - pos ||
                memcmp(buf, data + a->offset + pos, (size_t)n)) break;
            pos += (size_t)n;
        }
        close(fd);
        if (pos != a->size) return 0;
    }
    return 1;
}

static void install(void) {
    char path[PATH_MAX], self[PATH_MAX], root[PATH_MAX], home[PATH_MAX];
#ifdef __APPLE__
    uint32_t size = sizeof path;
    if (_NSGetExecutablePath(path, &size) || !realpath(path, self)) fail("prism");
#else
    if (!realpath("/proc/self/exe", self)) fail("prism");
#endif
    cache_root(root);
    // Resources are content-addressed. The role links additionally depend
    // on the executable, including copies made during bootstrap.
    struct stat st;
    if (stat(self, &st)) fail(self);
    char key[160];
    snprintf(key, sizeof key, "%s-%jx-%jx", asset_id,
             (uintmax_t)st.st_dev, (uintmax_t)st.st_ino);
    join(home, root, key);
    int lock = open(root, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
    if (lock < 0 || flock(lock, LOCK_EX)) fail(root);
    char pending[PATH_MAX];
    join(pending, root, "pending");
    discard_tree(pending);
    if (!matches(home, self)) {
        populate(pending, self);
        discard_tree(home);
        if (renameat(lock, "pending", lock, key)) fail(home);
    }
    close(lock);
    join(path, home, "lib");
    if (setenv("PRISM_EMBEDDED_LIB", path, 1)) fail("PRISM_EMBEDDED_LIB");
    if (setenv("PRISM_HOME", home, 1)) fail("PRISM_HOME");
}

static int is_link(const char *path) {
    struct stat st;
    return !lstat(path, &st) && S_ISLNK(st.st_mode);
}

// Match the split bootstrap launcher's writer policy.
static void lock_writer(int argc, char **argv) {
    if (argc < 3) return;
    const char *verb = argv[2];
    int gc = !strcmp(argv[1], "store") && !strcmp(verb, "gc");
    int patch = !strcmp(argv[1], "patch");
    int apply = !strcmp(verb, "apply");
    int edit = patch && (apply || !strcmp(verb, "commit") || !strcmp(verb, "discard"));
    if (!gc && !edit && !(patch && !strcmp(verb, "serve")) &&
        (strcmp(argv[1], "pkg") || strcmp(verb, "publish"))) return;
    char path[PATH_MAX], cache[PATH_MAX], store[PATH_MAX];
    struct stat st;
    if (edit && (argc == 5 + apply || (argc == 6 + apply && !strcmp(argv[3], "--root")))) {
        join(path, argv[argc - 2 - apply], "index");
        if (!stat(path, &st) && S_ISDIR(st.st_mode)) {
            prism_lock_store(path, 0);
            return;
        }
    }
    for (int i = 3; i < argc; ++i)
        if (gc ? !strcmp(argv[i], "--dry-run") :
            (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help"))) return;
    const char *root = setting("PRISM_STORE_PATH", NULL);
    if (!root) {
        const char *base = setting("XDG_CACHE_HOME", NULL);
        if (!base) {
            const char *user = setting("HOME", NULL);
            if (!user) return;
            join(cache, user, ".cache");
            base = cache;
        }
        join(store, base, "prism/store");
        root = store;
    }
    if (is_link(root)) return;
    if (gc) {
        join(path, root, "VERSION");
        if (stat(path, &st) || !S_ISREG(st.st_mode)) return;
    }
    join(path, root, "index");
    if (is_link(path)) return;
    if (directories(path)) fail(path);
    prism_lock_store(path, 0);
}

int main(int argc, char **argv) {
    const char *base = strrchr(argv[0], '/');
    base = base ? base + 1 : argv[0];
    int internal = strstr(argv[0], "/bin/") && is_link(argv[0]);
    if (internal && !strcmp(base, "store-host")) return prism_store_main(argc, argv);
    int worker = internal && !strcmp(base, "frontend");
    if (setenv("PRISM_INTERNAL_WORKER", worker ? "1" : "0", 1)) fail("worker");
    if (!worker) {
        if (setenv("PRISM_STDERR_TTY", isatty(2) ? "1" : "0", 1)) fail("tty");
        if (argc == 4 && !strcmp(argv[1], "draft") && argv[2][0] != '-')
            prism_lock_draft(argv[2], 0);
        else
            lock_writer(argc, argv);
    }
    if (!setting("PRISM_HOME", NULL) &&
        !(argc == 2 && (!strcmp(argv[1], "--version") || !strcmp(argv[1], "--help"))))
        install();
    return prism_runtime_main(argc, argv);
}
