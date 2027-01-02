/* Keep raw elements inside a numeric loop. The normal getter returns
 * the same bits in a box. Both getters borrow their input. */
#include "prism_tbuf.inc"
#include "prism_int.h"

long prism_tbuf_get_bits(long buffer, long i) {
    long *p = (long *)buffer;
    tbuf_range(p, i, 1);
    return tbuf_data(p)[i];
}

/* Transfer the buffer reference or detach once when it is shared. */
static long write_owned(long buffer, long index, const long *src, long count) {
    long i = prism_take_index(index);
    long *p = (long *)buffer;
    if (p[PRISM_RC_W] == 1) {
        tbuf_range(p, i, count);
        memcpy(tbuf_data(p) + i, src, (size_t)count * sizeof(long));
        return buffer;
    }
    long result = tbuf_write(buffer, i, src, count);
    prism_rc_dec(buffer);
    return result;
}

long prism_tbuf_set_bits(long buffer, long index, long bits) {
    return write_owned(buffer, index, &bits, 1);
}

long prism_tbuf_set_owned(long buffer, long index, long value) {
    long bits = prism_unbox(value);
    prism_rc_dec(value);
    return prism_tbuf_set_bits(buffer, index, bits);
}

long prism_tbuf_store2_owned(long buffer, long index, long lanes) {
    long data[PRISM_SIMD_WORDS] = {prism_simd_word(lanes, 0), prism_simd_word(lanes, 1)};
    prism_rc_dec(lanes);
    return write_owned(buffer, index, data, PRISM_SIMD_WORDS);
}
