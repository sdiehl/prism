#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#include <unistd.h>
#include "boundary.h"

static int full;

ssize_t journal_write(int fd, const void *bytes, size_t len) {
    if (!full) return write(fd, bytes, len);
    errno = ENOSPC;
    return -1;
}

/* Enumerate the real guest's boundaries, then repeat with one cut per process.
 * Inject ENOSPC on the actual log write without filling the host disk. */
void crash_point(const char *point, const char *operation) {
    static int step;
    ++step;
    if (getenv("LIST_POINTS")) fprintf(stderr, "@%d %s %s\n", step, operation, point);
    if (getenv("KILL_AT") && atoi(getenv("KILL_AT")) == step) {
        kill(getpid(), SIGKILL);
        for (;;) pause();
    }
    if (getenv("FULL_AT") && atoi(getenv("FULL_AT")) == step) full = 1;
    if (getenv("STOP_AT") && atoi(getenv("STOP_AT")) == step) {
        fputs("locked\n", stderr);
        fflush(stderr);
        raise(SIGSTOP);
    }
}
