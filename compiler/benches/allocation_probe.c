// Linked only into the instrumented copy of the workload. Counts include
// each fallback allocation once. The token itself never leaves the process.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct events {
    uint64_t calls;
    uint64_t hits;
};

static struct events sites[SITE_COUNT + 1];

void prism_observe_cell(uint64_t site, uint64_t token) {
    if (site >= SITE_COUNT) abort();
    sites[site].calls++;
    sites[site].hits += token != 0;
}

__attribute__((destructor)) static void save_counts(void) {
    FILE *out = fopen("sites.tsv", "w");
    if (!out) abort();
    for (size_t i = 0; i < SITE_COUNT; ++i) {
        fprintf(out, "%llu\t%llu\n", (unsigned long long)sites[i].calls,
                (unsigned long long)sites[i].hits);
    }
    if (fclose(out)) abort();
}

#ifdef OBSERVE_PEAK
static long high_water;
static uint64_t allocations;

void observe_peak(long live) {
    if (live > high_water) high_water = live;
    allocations++;
}

__attribute__((destructor)) static void save_peak(void) {
    FILE *out = fopen("peak.tsv", "w");
    if (!out) abort();
    fprintf(out, "%ld\t%llu\n", high_water, (unsigned long long)allocations);
    if (fclose(out)) abort();
}
#endif
