#ifndef PRISM_FOREIGN_H
#define PRISM_FOREIGN_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#define PRISM_FOREIGN_NOEXCEPT noexcept
#else
#define PRISM_FOREIGN_NOEXCEPT
#endif

/* A linked adapter borrows both counted UTF-8 inputs only during this call.
 * It must synchronously reply exactly once. The runtime copies the result
 * before reply returns. Neither context nor reply may be retained.
 * Catch foreign exceptions inside the adapter and report errors via reply.
 * Unwinding across this boundary violates the Prism calling convention. */
typedef void (*prism_foreign_reply)(void *context, const char *bytes, size_t length);
void prism_foreign_v1(const char *operation, size_t operation_length,
                      const char *request, size_t request_length,
                      void *context, prism_foreign_reply reply) PRISM_FOREIGN_NOEXCEPT;

#undef PRISM_FOREIGN_NOEXCEPT
#ifdef __cplusplus
}
#endif

#endif
