/* Forced into the two instrumented translation units only. */
void crash_point(const char *point, const char *operation);
#define PRISM_BOUNDARY(point) crash_point(point, names[tape.current])
#define PRISM_SQL_BOUNDARY(point) crash_point(point, "sqlite")
#ifndef PRISM_SQL_TEST
#include <sys/types.h>
ssize_t journal_write(int fd, const void *bytes, size_t len);
#define PRISM_LOG_WRITE journal_write
#endif
