/* Only linked into the local Darwin profiling image. */
#define _DARWIN_C_SOURCE
#include "prism_mem.c"
#include "prism_string.h"
#include "native_profile.c"

enum { CHECK, ELABORATE, EXECUTE, RENDER, DISPLAY, WIDTH };
static unsigned base;
static int inside_result;

void repl_phase(long stage) {
    if (stage == CHECK) {
        base = base ? base + WIDTH : 1;
        inside_result = 0;
    }
    if (stage == WIDTH) switch_phase(PHASE_LIMIT - 1);
    else if (base) switch_phase(base + stage);
}

/* Interactive.compile_expression generates a main that binds session_result()
 * and then runs the renderer. The first return to main starts rendering, even
 * if session_result tail-called another definition or resumed an effect. */
void repl_enter(long point) {
    if (!base || current != base + EXECUTE) return;
    long owner = prism_field((void *)point, 0);
    if (prism_str_len_bytes(owner) != 4 || memcmp(prism_str_data(owner), "main", 4))
        inside_result = 1;
    else if (inside_result)
        repl_phase(RENDER);
}
