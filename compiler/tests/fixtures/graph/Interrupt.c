/* Test the actual host's publication boundary without production fault flags.
 * Pause while the writer lock is held. The parent kills this process. */
#if defined(__linux__)
#define _XOPEN_SOURCE 700
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static void checkpoint(const char *point) {
    const char *where = getenv("INTERRUPT_AT");
    if (where && !strcmp(where, point)) {
        puts(point);
        fflush(stdout);
        for (;;) pause();
    }
}

static int watched_rename(int from, const char *source, int to, const char *target) {
    if (!strcmp(target, "HEAD")) checkpoint("before");
    int status = renameat(from, source, to, target);
    if (status == 0 && !strcmp(target, "HEAD")) checkpoint("after");
    return status;
}

#define renameat watched_rename
#include "../../../src/Runtime/store_host.c"
