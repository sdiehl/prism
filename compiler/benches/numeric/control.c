/* A separate translation unit keeps the repeated calls opaque to LLVM. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void saxpy(double *, const double *, long);
void update(double *, long);
double dot(const double *, const double *, long);

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    long n = 32768;
    double *x = malloc(sizeof(double) * n);
    double *y = malloc(sizeof(double) * n);
    if (!x || !y) return 1;
    for (long i = 0; i < n; i++) {
        x[i] = (i % 31 - 15) / 17.0;
        y[i] = (i % 97 - 48) / 37.0;
    }
    double result = 0;
    if (!strcmp(argv[1], "dot")) {
        for (int j = 0; j < 1024; j++) result += dot(x, y, n);
    } else if (!strcmp(argv[1], "saxpy")) {
        for (int j = 0; j < 4096; j++) saxpy(y, x, n);
    } else if (!strcmp(argv[1], "update")) {
        for (int j = 0; j < 4096; j++) update(y, n);
    } else return 1;
    /* Compare all result bits outside the loop, including signed zero. */
    fwrite(&result, sizeof result, 1, stdout);
    fwrite(y, sizeof *y, n, stdout);
    free(x);
    free(y);
    return ferror(stdout);
}
