#include "prism_foreign.h"
#include <stdio.h>
#include <string.h>

static unsigned calls;

void prism_foreign_v1(const char *op, size_t n, const char *input, size_t length,
                      void *context, prism_foreign_reply reply) {
    if (n == 4 && !memcmp(op, "none", n)) return;
    if (n == 5 && !memcmp(op, "twice", n)) reply(context, "", 0);
    if (n == 3 && !memcmp(op, "bad", n)) {
        reply(context, "\xff", 1);
        return;
    }
    if (n != 4 || memcmp(op, "echo", n)) {
        reply(context, "unexpected operation", 20);
        return;
    }
    printf("%u %zu\n", ++calls, length);
    reply(context, length ? input : NULL, length);
}
