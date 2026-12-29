#if defined(PROFILE_RESOURCES) && defined(__APPLE__)
#define _DARWIN_C_SOURCE
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif
// Compile against the frozen runtime source, in the probe executable only.
#include "prism_mem.c"

typedef struct {
    long cells, bytes, inc, dec;
} Counters;

static Counters totals[PASS_COUNT], last;
#ifdef PROFILE_CLOCK
#include <time.h>
static double elapsed[PASS_COUNT], previous;
static double clock_seconds(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) abort();
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
__attribute__((constructor)) static void begin_profile(void) {
    previous = clock_seconds();
}
#endif

#ifdef PROFILE_RESOURCES
static unsigned long long retired[PASS_COUNT], prior_count;
static int unavailable;
static unsigned long long instructions(void) {
#ifdef __APPLE__
    struct rusage_info_v4 info;
    if (!proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&info))
        return info.ri_instructions;
#endif
    return 0;
}
#endif

static long active;
static long entries[PASS_COUNT], calls[PASS_COUNT];

// Intervals are exclusive, including work resumed by the effect driver.
static void change(long next) {
#ifdef PROFILE_CLOCK
    double now_s = clock_seconds();
    elapsed[active] += now_s - previous;
    previous = now_s;
#endif
#ifdef PROFILE_RESOURCES
    unsigned long long count = instructions();
    if (!count || count < prior_count) unavailable = 1;
    if (!unavailable) retired[active] += count - prior_count;
    prior_count = count;
#endif
    Counters now = {prism_alloc_total, prism_alloc_bytes, prism_rc_incs, prism_rc_decs};
    Counters *out = &totals[active];
    out->cells += now.cells - last.cells;
    out->bytes += now.bytes - last.bytes;
    out->inc += now.inc - last.inc;
    out->dec += now.dec - last.dec;
    last = now;
    active = next;
    entries[next]++;
}

void frontend_mark(long id, long occurrence) {
    if (++calls[id] == occurrence) {
        change(id);
        fprintf(stderr, "begin %ld\n", id);
    }
}

void frontend_transition(long id, long allowed) {
    if ((1L << active) & allowed) change(id);
}

__attribute__((destructor)) static void finish_profile(void) {
    change(0);
    for (long i = 0; i < PASS_COUNT; i++) {
        Counters row = totals[i];
#ifdef PROFILE_RESOURCES
        if (!unavailable) fprintf(stderr, "instructions %ld %llu\n", i, retired[i]);
#endif
#ifdef PROFILE_CLOCK
        fprintf(stderr, "seconds %ld %.9f\n", i, elapsed[i]);
#endif
        fprintf(stderr, "pass %ld %ld %ld %ld %ld %ld\n", i, entries[i],
                row.cells, row.bytes, row.inc, row.dec);
    }
}

#ifdef PROFILE_RESOURCES
#ifdef __APPLE__
__attribute__((destructor)) static void disk_bytes(void) {
    struct rusage_info_v2 info;
    if (!proc_pid_rusage(getpid(), RUSAGE_INFO_V2, (rusage_info_t *)&info))
        fprintf(stderr, "disk %llu %llu\n", (unsigned long long)info.ri_diskio_bytesread,
                (unsigned long long)info.ri_diskio_byteswritten);
}
#elif defined(__linux__)
__attribute__((destructor)) static void disk_bytes(void) {
    FILE *f = fopen("/proc/self/io", "r");
    if (!f) return;
    char key[64];
    unsigned long long n, reads = 0, writes = 0;
    while (fscanf(f, "%63s %llu", key, &n) == 2) {
        if (!strcmp(key, "read_bytes:")) reads = n;
        if (!strcmp(key, "write_bytes:")) writes = n;
    }
    fclose(f);
    fprintf(stderr, "disk %llu %llu\n", reads, writes);
}
#endif
#endif

#ifdef PROFILE_GROUPS
#include "prism_string.h"

// The frozen check_group argument is a nonempty List((Decl, Bool)).
// Label a recursive component by its first declaration. Never retain a
// pointer into the compiler's heap after the probe returns.
static long first_field(long cell) {
    if (!cell || (cell & 7) || ((long *)cell)[PRISM_ARITY_W] < 1) abort();
    return ((long *)cell)[PRISM_HDR_WORDS];
}

// Effect handlers can resume work after a return. Charge through the next
// group entry, closing the last interval when project emission starts.
void frontend_group(long group) {
    static char *name;
    static long bytes;
    static unsigned long long start;
    static double began;
    if (name) {
        unsigned long long end = instructions();
        fprintf(stderr, "group %llu %ld %.9f %s\n",
                start && end >= start ? end - start : 0,
                prism_alloc_bytes - bytes, clock_seconds() - began, name);
        free(name);
        name = NULL;
    }
    if (group) {
        long key = first_field(first_field(first_field(group)));
        size_t size = (size_t)prism_str_len_bytes(key);
        name = malloc(size + 1);
        if (!name) abort();
        memcpy(name, prism_str_data(key), size);
        name[size] = 0;
        bytes = prism_alloc_bytes;
        began = clock_seconds();
        start = instructions();
    }
}
#endif
