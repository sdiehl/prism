/* tests/cases/perf/tensor_matmul.pr with __N__=512. Use -O2 -ffp-contract=off. */
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    enum { m = 512, k = 512, n = 512 };
    double *a = malloc(m * k * sizeof(double));
    double *b = malloc(k * n * sizeof(double));
    double *out = calloc(m * n, sizeof(double));
    if (!a || !b || !out) abort();
    for (int i = 0; i < m * k; ++i) a[i] = 1.5;
    for (int i = 0; i < k * n; ++i) b[i] = 3.0;
    for (int i = 0; i < m; ++i)
        for (int p = 0; p < k; ++p)
            for (int j = 0; j < n; ++j)
                out[i * n + j] += a[i * k + p] * b[p * n + j];
    double sum = 0;
    for (int i = 0; i < m * n; ++i) sum += out[i];
    printf("%.17g\n", sum);
    free(a);
    free(b);
    free(out);
}
