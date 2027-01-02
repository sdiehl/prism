/* The part of the C library that the runtime uses. The host supplies the
 * imports at the end. Every standard header name resolves to this file. */
#ifndef PRISM_WASM_LIBC_H
#define PRISM_WASM_LIBC_H
#include <float.h>
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>

typedef long ssize_t;
typedef long time_t;

extern int errno;
enum { ENOENT = 2, EINTR = 4, EBADF = 9, ENOMEM = 12, EINVAL = 22, ESPIPE = 29, ERANGE = 34, ENOSYS = 38 };

_Noreturn void abort(void);
_Noreturn void exit(int);
#define EXIT_FAILURE 1
#define EXIT_SUCCESS 0
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
char *getenv(const char *);
long strtol(const char *, char **, int);
double strtod(const char *, char **);
int system(const char *);
#define WIFEXITED(status) (((status) & 127) == 0)
#define WEXITSTATUS(status) (((status) >> 8) & 255)

void *memcpy(void *restrict, const void *restrict, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);
void *memchr(const void *, int, size_t);
size_t strlen(const char *);
int strcmp(const char *, const char *);
int strncmp(const char *, const char *, size_t);
int isspace(int);

typedef struct File FILE;
extern FILE *const stdin, *const stdout, *const stderr;
#define BUFSIZ 8192
#define EOF (-1)
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
FILE *fopen(const char *, const char *);
int fclose(FILE *);
int fgetc(FILE *);
int ferror(FILE *);
void clearerr(FILE *);
int fflush(FILE *);
int fseek(FILE *, long, int);
long ftell(FILE *);
size_t fread(void *, size_t, size_t, FILE *);
size_t fwrite(const void *, size_t, size_t, FILE *);
int fputc(int, FILE *);
int fputs(const char *, FILE *);
int putchar(int);
int remove(const char *);
ssize_t getline(char **, size_t *, FILE *);
int printf(const char *, ...) __attribute__((format(printf, 1, 2)));
int fprintf(FILE *, const char *, ...) __attribute__((format(printf, 2, 3)));
int snprintf(char *, size_t, const char *, ...) __attribute__((format(printf, 3, 4)));

#define O_RDONLY 0
int open(const char *, int, ...);
ssize_t read(int, void *, size_t);
int close(int);

enum { CLOCK_REALTIME, CLOCK_MONOTONIC };
struct timespec {
    time_t tv_sec;
    long tv_nsec;
};
int clock_gettime(int, struct timespec *);

/* The entry point runs on a thread of its own. Here it is the caller's. */
typedef int pthread_t, pthread_attr_t;
int pthread_attr_init(pthread_attr_t *);
int pthread_attr_setstacksize(pthread_attr_t *, size_t);
int pthread_attr_destroy(pthread_attr_t *);
int pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int pthread_join(pthread_t, void **);

typedef double double_t;
typedef float float_t;
#define HUGE_VAL __builtin_huge_val()
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)
#define signbit(x) __builtin_signbit(x)
double sin(double), cos(double), tan(double), asin(double), acos(double), atan(double);
double sinh(double), cosh(double), tanh(double), exp(double), exp2(double), expm1(double);
double log(double), log2(double), log10(double), log1p(double), cbrt(double), sqrt(double);
double pow(double, double), atan2(double, double), hypot(double, double), fmod(double, double);
double floor(double), ceil(double), trunc(double), round(double), rint(double);
double nearbyint(double), fabs(double), copysign(double, double), scalbn(double, int);

#define HOST(name) __attribute__((import_module("host"), import_name(name)))
HOST("write") void host_write(int fd, const void *bytes, size_t n);
HOST("read") size_t host_read(int fd, void *bytes, size_t n);
HOST("clock") long host_clock(int id);
HOST("random") void host_random(void *bytes, size_t n);
HOST("exit") _Noreturn void host_exit(int code);
#endif
