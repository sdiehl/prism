// Called at the reuse decision, before recursion consumes the right list.
// Frozen 64-bit list layout has the tag at word one and Nil has tag zero.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t copied, empty, fresh;

void observe_append(uintptr_t token, uintptr_t right) {
    const int64_t *ys = (const int64_t *)right;
    copied++;
    if (ys[1] == 0) {
        empty++;
        if (!token) fresh++;
    }
}

__attribute__((destructor)) static void report(void) {
    FILE *out = fopen("append.tsv", "w");
    if (!out) abort();
    fprintf(out, "%llu\t%llu\t%llu\n", (unsigned long long)copied,
            (unsigned long long)empty, (unsigned long long)fresh);
    if (fclose(out)) abort();
}
