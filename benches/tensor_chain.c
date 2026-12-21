/* tests/cases/perf/tensor_chain.pr with __N__=8192. Use -O2 -ffp-contract=off. */
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    enum { rows = 256, cols = 8192, n = rows * cols };
    double *a = malloc(n * sizeof(double)), *b = malloc(n * sizeof(double));
    double *c = malloc(n * sizeof(double)), *out = malloc(rows * sizeof(double));
    if (!a || !b || !c || !out) abort();
    for (int i = 0; i < n; ++i) a[i] = 1.5;
    for (int i = 0; i < n; ++i) b[i] = 3.0;
    for (int i = 0; i < n; ++i) c[i] = 0.25;
    double sum = 0;
    for (int i = 0; i < n; ++i) sum += a[i] * b[i] + c[i];
    printf("%.17g\n", sum);
    for (int r = 0; r < rows; ++r) {
        double acc = 0;
        for (int j = 0; j < cols; ++j) {
            int i = r * cols + j;
            acc += a[i] * b[i] + c[i];
        }
        out[r] = acc;
    }
    sum = 0;
    for (int r = 0; r < rows; ++r) sum += out[r];
    printf("%.17g\n", sum);
    free(a);
    free(b);
    free(c);
    free(out);
}
