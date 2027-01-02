#ifndef PRISM_TIMER_H
#define PRISM_TIMER_H

#include <errno.h>
#include <time.h>

/* A restart or interrupted sleep must not grant a new relative timeout.
 * Read the wall clock again after every wake, including early signals. */
static inline long wait_for_deadline(long deadline, long (*wall)(void)) {
    const long second = 1000000000L;
    for (;;) {
        long now = wall();
        if (now >= deadline) return now;
        long remaining = deadline - now;
        struct timespec wait = { remaining / second, remaining % second };
        if (nanosleep(&wait, NULL) && errno != EINTR) return -1;
    }
}
#endif
