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

static long active;
static long entries[PASS_COUNT], calls[PASS_COUNT];

// Intervals are exclusive, including work resumed by the effect driver.
static void change(long next) {
#ifdef PROFILE_CLOCK
    double now_s = clock_seconds();
    elapsed[active] += now_s - previous;
    previous = now_s;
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
#ifdef PROFILE_CLOCK
        fprintf(stderr, "seconds %ld %.9f\n", i, elapsed[i]);
#endif
        fprintf(stderr, "pass %ld %ld %ld %ld %ld %ld\n", i, entries[i],
                row.cells, row.bytes, row.inc, row.dec);
    }
}
