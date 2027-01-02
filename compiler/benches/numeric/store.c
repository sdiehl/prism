/* Private experiment on the single owning store in update.pr and saxpy.pr.
 * Use the runtime's layout, bit operations and range check verbatim. */
#include "prism_tbuf.c"

static long writes, copies, shared;

long probe_set(long b, long i, long value) {
    writes++;
    shared += ((long *)b)[PRISM_RC_W] != 1;
    long next = prism_tbuf_set(b, i, value);
    copies += next != b;
    return next;
}

__attribute__((destructor)) static void report(void) {
    if (writes) fprintf(stderr, "stores %ld shared %ld copies %ld\n", writes, shared, copies);
}

long direct_set(long b, long i, long value) {
    long *p = (long *)b;
    tbuf_range(p, i, 1);
    tbuf_data(p)[i] = value;
    return b;
}

long borrowed_set(long b, long i, long value) {
    prism_rc_inc(b);
    return direct_set(b, i, value);
}

/* Consume the caller's reference. Keep the ordinary sharing fallback. */
long consuming_set(long b, long i, long value) {
    if (((long *)b)[PRISM_RC_W] == 1) return direct_set(b, i, value);
    long next = prism_tbuf_set(b, i, value);
    prism_rc_dec(b);
    return next;
}
