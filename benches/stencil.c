/* Compare examples/stencil.pr at n=256. Compile with -O2 -ffp-contract=off. */
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    enum { n = 256, mid = n / 2, steps = 200 };
    double *a = calloc(n * n, sizeof(double));
    double *b = calloc(n * n, sizeof(double));
    if (!a || !b) abort();
    for (int k = 0; k < n; ++k) a[k] = b[k] = 1;
    for (int t = 0; t < steps; ++t) {
        for (int i = 1; i < n - 1; ++i) {
            for (int j = 1; j < n - 1; ++j) {
                int p = i * n + j;
                b[p] = 0.25 * (a[p - n] + a[p + n] + a[p - 1] + a[p + 1]);
            }
        }
        double *tmp = a;
        a = b;
        b = tmp;
    }
    printf("below the hot edge: %.16g\ncentre: %.17g\nabove the cold edge: %g\n",
           a[n + mid], a[mid * n + mid], a[(n - 2) * n + mid]);
    free(a);
    free(b);
}
