// clang -O3 -ffp-contract=off heat.c -o heat
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { N = 256 };
typedef double Row[N];
static Row first[N], second[N];

int main(void) {
    Row *a = first, *b = second;
    for (int j = 0; j < N; ++j) a[0][j] = b[0][j] = 1.0;
    double change;
    do {
        for (int i = 1; i < N - 1; ++i)
            for (int j = 1; j < N - 1; ++j)
                b[i][j] = 0.25 * (a[i-1][j] + a[i+1][j] + a[i][j-1] + a[i][j+1]);
        // Use the same vectorizable maximum as the buffer reduction.
        // Positive IEEE doubles compare in unsigned bit order.
        uint64_t peak = 0;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                double d = fabs(b[i][j] - a[i][j]);
                uint64_t bits;
                memcpy(&bits, &d, sizeof bits);
                if (bits > peak) peak = bits;
            }
        memcpy(&change, &peak, sizeof change);
        Row *tmp = a;
        a = b;
        b = tmp;
    } while (change > 0.001);
    double sum = 0;
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) sum += a[i][j];
    printf("%.17g\n", sum);
}
