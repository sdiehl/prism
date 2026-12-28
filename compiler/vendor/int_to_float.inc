/* Keep the most significant limb and a sticky low bit. A single unsigned
 * conversion then rounds ties to even, even for integers spanning many
 * limbs. Scaling by the exact power of two can only overflow to infinity. */
static double big_to_double(long w) {
    const long limb_bits = 64;
    const long max_limbs = 1024 / limb_bits;
    long n = big_mag(w);
    if (!n) return 0.0;
    if (n > max_limbs) return __builtin_huge_val();
    const unsigned long *m = big_limbs(w);
    unsigned long top = m[n - 1];
    if (n == 1) return (double)top;
    int shift = __builtin_clzl(top);
    unsigned long next = m[n - 2];
    unsigned long lost = next << shift;
    if (shift) top = (top << shift) | (next >> (limb_bits - shift));
    for (long i = 0; !lost && i < n - 2; ++i) lost |= m[i];
    top |= (unsigned long)(lost != 0);
    long scale = (n - 1) * limb_bits - shift;
    const long exponent_bias = 1023;
    const long fraction_bits = 52;
    long exponent = (scale + exponent_bias) << fraction_bits;
    double factor;
    memcpy(&factor, &exponent, sizeof factor);
    return (double)top * factor;
}

long prism_int_to_float(long w) {
    double value;
    if (w & 1) {
        value = (double)(w >> 1);
    } else {
        value = big_to_double(w);
        if (big_count(w) < 0) value = -value;
    }
    long bits;
    memcpy(&bits, &value, sizeof bits);
    return prism_box(bits);
}

