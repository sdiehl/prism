// Observe copy-on-write decisions without retaining an extra reference.
#include <stdint.h>
#include <stdio.h>

extern int64_t prism_tbuf_set(int64_t, int64_t, int64_t);
static long calls;
static long copies;

int64_t observed_set(int64_t buffer, int64_t index, int64_t value) {
    int64_t result = prism_tbuf_set(buffer, index, value);
    calls++;
    copies += buffer != result;
    return result;
}

__attribute__((destructor)) static void report_copies(void) {
    fprintf(stderr, "%ld calls %ld copies\n", calls, copies);
}
