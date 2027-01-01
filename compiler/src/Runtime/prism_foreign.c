/* Separate archive member. Only a live call pulls in the adapter symbol.
 * Deliberately absent from the replay archive and compile-time evaluator. */
#include "prism_foreign.h"
#include "prism_array.h"
#include "prism_string.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

static _Noreturn void invalid_reply(const char *reason) {
    fprintf(stderr, "Foreign: %s\n", reason);
    abort();
}

static void copy_reply(void *context, const char *bytes, size_t length) {
    long *result = context;
    if (*result != 0) invalid_reply("adapter replied twice");
    if (length > LONG_MAX / 2 || (!bytes && length != 0))
        invalid_reply("invalid reply length");
    if (!length) bytes = "";
    if (!prism_utf8_valid((const unsigned char *)bytes, (long)length))
        invalid_reply("reply is not UTF-8");
    *result = prism_str_lit(bytes, (long)length);
}

long prism_prim_foreign_call(long operation, long request) {
    long result = 0;
    prism_foreign_v1(prism_str_data(operation), (size_t)prism_str_len_bytes(operation),
                     prism_str_data(request), (size_t)prism_str_len_bytes(request),
                     &result, copy_reply);
    if (!result) invalid_reply("adapter did not reply");
    return result;
}
