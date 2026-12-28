/* Included only in the private copy of prism_mem.c. Packet tags are read
 * from this exact capture. Never inspect a packet after a consuming call. */
#include "prism_effect.h"

static long peak, captures, returned, suspended, transfers, installs, binds, arrows;
static long saved_fields, snoc, concat, uncons, armed, discharged, abandoned;
static long delivered_now, delivered_later;
enum { FALSE_WORD = 1, TRUE_WORD = 3 };

void sample_command(long word) {
    long *p = (long *)word;
    switch (p[PRISM_TAG_W]) {
        case TAG_RETURNED: returned++; break;
        case TAG_SUSPENDED: suspended++; break;
        case TAG_TRANSFER: transfers++; break;
        case TAG_APPLY: arrows++; break;
        case TAG_BIND:
        case TAG_INSTALL: {
            if (p[PRISM_TAG_W] == TAG_BIND) binds++;
            else installs++;
            long *callback = (long *)p[PRISM_HDR_WORDS + 1];
            saved_fields += callback[PRISM_ARITY_W];
            break;
        }
        default: abort();
    }
}

void sample_delivery(long word) {
    switch (((long *)word)[PRISM_TAG_W]) {
        case TAG_RETURNED: delivered_now++; break;
        case TAG_SUSPENDED: delivered_later++; break;
        default: abort();
    }
}

long probe_taq_snoc(long q, long k) { snoc++; return prism_taq_snoc(q, k); }
long probe_taq_concat(long q, long r) { concat++; return prism_taq_concat(q, r); }
long probe_taq_uncons(long q) { uncons++; return prism_taq_uncons(q); }

/* In this machine only cleanup guards use RefNew and RefSet. ReadCell in
 * the guard helper polls the obligation. The other read tests abandonment. */
long probe_ref_new(long v) {
    if (v != TRUE_WORD) abort();
    armed++;
    return prism_ref_new(v);
}
void probe_ref_set(long ref, long v) {
    if (v != FALSE_WORD) abort();
    if (((long *)ref)[PRISM_HDR_WORDS] == TRUE_WORD) discharged++;
    prism_ref_set(ref, v);
}
long probe_ref_get(long ref) {
    long v = prism_ref_get(ref);
    if (v == TRUE_WORD) abandoned++;
    return v;
}

static void report_samples(void) {
#define REPORT(k) fprintf(stderr, "sample " #k " %ld\n", k)
    REPORT(peak); REPORT(captures); REPORT(returned); REPORT(suspended);
    REPORT(transfers); REPORT(installs); REPORT(binds); REPORT(arrows);
    REPORT(saved_fields); REPORT(snoc); REPORT(concat); REPORT(uncons);
    REPORT(armed); REPORT(discharged); REPORT(abandoned);
    REPORT(delivered_now); REPORT(delivered_later);
#undef REPORT
}
