/* Compile twice, changing only the pointer contract. Read-only operands
 * may coincide. Only a writable destination gets exclusive access. */
#ifndef OUT
#define OUT
#endif

void saxpy(double *OUT y, const double *x, long n) {
    for (long i = 0; i < n; i++) y[i] = 1.25 * x[i] + y[i];
}

void update(double *OUT y, long n) {
    for (long i = 0; i < n; i++) y[i] += 1.0;
}

double dot(const double *x, const double *y, long n) {
    double sum = 0.0;
    for (long i = 0; i < n; i++) sum += x[i] * y[i];
    return sum;
}
