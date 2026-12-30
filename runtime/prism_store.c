#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE                                                                                \
    1 /* NOLINT(bugprone-reserved-identifier,cert-dcl37-c,cert-dcl51-cpp): the standard glibc      \
         feature-test macro */
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1 /* NOLINT(bugprone-reserved-identifier,cert-dcl37-c,cert-dcl51-cpp) */
#endif
/* Best-effort Incr cache. Share the compiler's sharded object layout, ref
 * format and writer lock. A failed read or a stale digest is a cache miss. */
#include "prism_mem.h"
#include "prism_string.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

#define REF_HEADER "prism-store-refs\tv1\n"
#define HASH_LEN 64

static int folder(const char *path) {
    return mkdir(path, 0700) == 0 || errno == EEXIST;
}

static int store_path(char *out, long root, const char *suffix) {
    long n = prism_str_len_bytes(root);
    if (n <= 0 || n >= PATH_MAX || memchr(prism_str_data(root), 0, (size_t)n)) return 0;
    int size = snprintf(out, PATH_MAX, "%.*s/%s", (int)n, prism_str_data(root), suffix);
    return size > 0 && size < PATH_MAX;
}

static int object_path(char *out, long root, const char *hash, int create) {
    char shard[sizeof "objects/ab"];
    if (create) {
        snprintf(shard, sizeof shard, "objects/%.2s", hash);
        if (!store_path(out, root, "objects") || !folder(out) || !store_path(out, root, shard) ||
            !folder(out))
            return 0;
    }
    char suffix[sizeof "objects//" + HASH_LEN];
    snprintf(suffix, sizeof suffix, "objects/%.2s/%s", hash, hash + 2);
    return store_path(out, root, suffix);
}

static int valid_key(long key) {
    const char *p = prism_str_data(key);
    size_t n = (size_t)prism_str_len_bytes(key);
    return n > 0 && !memchr(p, 0, n) && !memchr(p, '\t', n) && !memchr(p, '\n', n);
}

/* Copy unrelated bindings verbatim on update. Never replace a malformed
 * index with one reconstructed from a partial read. */
static int refs(const char *path, long key, char *hash, FILE *out) {
    FILE *in = fopen(path, "rb");
    if (!in && (!out || errno != ENOENT)) return 0;
    char *line = NULL;
    size_t cap = 0;
    size_t n = (size_t)prism_str_len_bytes(key);
    const char *name = prism_str_data(key);
    int found = 0, ok = 1;
    if (in && (getline(&line, &cap, in) != sizeof REF_HEADER - 1 || strcmp(line, REF_HEADER) != 0))
        ok = 0;
    if (out && fputs(REF_HEADER, out) == EOF) ok = 0;
    while (in && ok) {
        ssize_t len = getline(&line, &cap, in);
        if (len < 0) {
            ok = feof(in) && !ferror(in);
            break;
        }
        char *tab = strchr(line, '\t');
        if (!tab || tab == line || tab + 1 - line != len - HASH_LEN - 1 || line[len - 1] != '\n' ||
            strspn(tab + 1, "0123456789abcdef") != HASH_LEN) {
            ok = 0;
            break;
        }
        size_t width = (size_t)(tab - line);
        int order = memcmp(line, name, width < n ? width : n);
        if (!order) order = (width > n) - (width < n);
        if (order == 0 && !out) {
            memcpy(hash, tab + 1, HASH_LEN);
            hash[HASH_LEN] = 0;
            found = 1;
        }
        if (out && !found && order >= 0) {
            ok = fwrite(name, 1, n, out) == n && fprintf(out, "\t%s\n", hash) > 0;
            found = 1;
        }
        if (ok && out && order != 0) ok = fwrite(line, 1, (size_t)len, out) == (size_t)len;
    }
    if (in) fclose(in);
    free(line);
    if (out && !found && ok)
        return fwrite(name, 1, n, out) == n && fprintf(out, "\t%s\n", hash) > 0;
    return ok && found;
}

static long checked_blob(const char *path, const char *hash) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    struct stat st;
    long result = 0;
    if (!fstat(fileno(f), &st) && S_ISREG(st.st_mode) && st.st_size >= 0) {
        size_t n = (size_t)st.st_size;
        char *data = malloc(n + 1);
        if (data && fread(data, 1, n, f) == n && fgetc(f) == EOF && !ferror(f)) {
            long actual = prism_blake3_bytes(data, (long)n);
            if (!memcmp(prism_str_data(actual), hash, HASH_LEN))
                result = prism_str_lit(data, (long)n);
            prism_rc_dec(actual);
        }
        free(data);
    }
    fclose(f);
    return result;
}

static long load_blob(long root, long key) {
    char path[PATH_MAX], hash[HASH_LEN + 1];
    if (!valid_key(key) || !store_path(path, root, "index/refs") || !refs(path, key, hash, NULL) ||
        !object_path(path, root, hash, 0))
        return 0;
    return checked_blob(path, hash);
}

long prism_store_get(long root, long key) {
    long blob = load_blob(root, key);
    return blob ? blob : prism_str_lit("", 0);
}

long prism_store_has(long root, long key) {
    long blob = load_blob(root, key);
    if (!blob) return 0;
    prism_rc_dec(blob);
    return 1;
}

static int publish(const char *path, long key, char *hash, long value) {
    char tmp[PATH_MAX];
    int len = snprintf(tmp, sizeof tmp, "%s.XXXXXX", path);
    if (len < 0 || len >= PATH_MAX) return 0;
    int fd = mkstemp(tmp);
    if (fd < 0) return 0;
    FILE *out = fdopen(fd, "wb");
    int ok = 0;
    if (out) {
        if (hash)
            ok = refs(path, key, hash, out);
        else {
            size_t n = (size_t)prism_str_len_bytes(value);
            ok = fwrite(prism_str_data(value), 1, n, out) == n;
        }
        if (fclose(out)) ok = 0;
    } else
        close(fd);
    if (ok && rename(tmp, path) == 0) return 1;
    unlink(tmp);
    return 0;
}

long prism_store_put(long root, long key, long value) {
    char path[PATH_MAX];
    if (!valid_key(key) || !store_path(path, root, "index")) return 0;
    for (char *p = path + 1; *p; p++) {
        if (*p != '/') continue;
        *p = 0;
        if (!folder(path)) return 0;
        *p = '/';
    }
    if (!folder(path) || !store_path(path, root, "index/lock")) return 0;
    int fd = open(path, O_CREAT | O_WRONLY | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) return 0;
    if (!flock(fd, LOCK_EX | LOCK_NB)) {
        long digest = prism_blake3(value);
        char *hash = prism_str_data(digest);
        if (object_path(path, root, hash, 1)) {
            long old = checked_blob(path, hash);
            if ((old || publish(path, key, NULL, value)) && store_path(path, root, "index/refs"))
                publish(path, key, hash, 0);
            if (old) prism_rc_dec(old);
        }
        prism_rc_dec(digest);
    }
    close(fd);
    return 0;
}
