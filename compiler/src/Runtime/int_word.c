/* Compile the pinned integer implementation here so the native ABI can
 * borrow its low-word projection without allocating a boxed I64. */
#include "prism_int.inc"

long prism_int_word(long w) {
    return (long)int_low64(w);
}

/* Normalization puts every representable Int in an immediate. A promoted
 * integer therefore lies strictly outside the entire immediate range.
 * Comparing unlike representations must not allocate a temporary cell. */
long prism_int_compare(long a, long b) {
    if (a & 1) {
        if (b & 1) return (a > b) - (a < b);
        return big_count(b) < 0 ? 1 : -1;
    }
    if (b & 1) return big_count(a) < 0 ? -1 : 1;
    return prism_big_cmp(a, b);
}

/* Preserve the low status byte, but never let a nonzero request report
 * success. Adapt before the live and recording runtimes diverge. */
long prism_exit_int(long w) {
    long status = prism_int_word(w) & 255;
    /* Tagged zero is the only representation allowed to exit successfully. */
    return prism_exit(w != 1 && !status ? 1 : status);
}
