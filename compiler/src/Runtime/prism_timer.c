#define _POSIX_C_SOURCE 200809L
#include "prism_timer.h"

extern long prism_prim_wall_now(void);

/* The replay runtime also checks the identity of the waiting queue. */
long prism_prim_wait_until(long deadline, long queue) {
    (void)queue;
    return wait_for_deadline(deadline, prism_prim_wall_now);
}
