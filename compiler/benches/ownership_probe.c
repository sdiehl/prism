#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
/* Link these two runtime units into the benchmark only. Reading their private
 * counters here leaves the production ABI and generated programs unchanged. */
#define prism_reuse_token runtime_reuse_token
#define prism_eprint runtime_eprint
#include "prism_mem.c"
#include "prism_io.c"
#undef prism_reuse_token
#undef prism_eprint
#include <sys/resource.h>

static long attempts;

long prism_reuse_token(long v) {
    attempts++;
    return runtime_reuse_token(v);
}

static double seconds(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t) != 0) abort();
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}

long prism_eprint(long s) {
    const char prefix[] = "phase ";
    const char *text = prism_str_data(s);
    size_t n = (size_t)prism_str_len_bytes(s);
    if (n < sizeof(prefix) || memcmp(text, prefix, sizeof(prefix) - 1) != 0)
        return runtime_eprint(s);
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) != 0) abort();
    fprintf(stderr, "%.*s %.9f %.9f %ld %ld %ld %ld %ld %ld %ld %ld\n",
            (int)n - 1, text, seconds(CLOCK_MONOTONIC), seconds(CLOCK_PROCESS_CPUTIME_ID),
            usage.ru_maxrss, prism_alloc_total, prism_alloc_bytes, prism_live_cells,
            prism_rc_incs, prism_rc_decs, attempts, prism_reuse_hits);
    return 0;
}
