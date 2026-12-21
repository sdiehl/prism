/* Build with -Iruntime -fsanitize=fuzzer,address,undefined or define
 * PRISM_ARENA_REPLAY for the deterministic smoke corpus. Include the allocator
 * so containment and poisoned padding can be checked without exporting internals. */
#include "prism_arena.c"
#include <assert.h>

enum { BLOCK = 256, MAX_STEPS = 256, ALIGN_BITS = 9 };

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    PrismArena *a = prism_arena_create(BLOCK);
    assert(a);
    size_t used = 0;
    for (size_t i = 0; i + 2 < size && i / 3 < MAX_STEPS; i += 3) {
        unsigned op = data[i];
        size_t align = (size_t)1 << (data[i + 1] % ALIGN_BITS);
        size_t n = data[i + 2];
        switch (op % 8) {
        case 0:
            prism_arena_reset(a);
            used = 0;
            break;
        case 1:
            prism_arena_destroy(a);
            a = prism_arena_create(BLOCK);
            assert(a);
            used = 0;
            break;
        case 2:
            assert(!prism_arena_alloc_aligned(a, SIZE_MAX, align));
            break;
        default: {
            if (op & 128) n += BLOCK;
            PrismBlock *prev = a->cur;
            size_t end = prev->off;
            unsigned char *p;
            if (op & 64) {
                align = PRISM_ARENA_ALIGN;
                p = prism_arena_alloc(a, n);
            } else {
                p = prism_arena_alloc_aligned(a, n, align);
            }
            assert(p && (uintptr_t)p % align == 0);
            PrismBlock *b = a->cur;
            size_t off = (uintptr_t)p - (uintptr_t)b->data;
            assert(off <= b->cap && n <= b->cap - off);
            assert(b != prev || off >= end);
            assert(b->off == off + n);
#if defined(PRISM_CELL_ASAN) || defined(__SANITIZE_ADDRESS__)
            if (b == prev && off > end) assert(__asan_address_is_poisoned(p - 1));
            if (b->off < b->cap) assert(__asan_address_is_poisoned(p + n));
#endif
            memset(p, op, n);
            used += n;
            break;
        }
        }
        assert(prism_arena_used(a) == used);
    }
    prism_arena_reset(a);
    void *first = prism_arena_alloc(a, 1);
    prism_arena_reset(a);
    assert(first && prism_arena_alloc(a, 1) == first);
    prism_arena_destroy(a);
    return 0;
}

#ifdef PRISM_ARENA_REPLAY
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void) {
    static const uint8_t tape[] = {
        3,0,1, 4,6,17, 5,6,0, 6,4,255, 7,5,1, 2,8,0, 0,0,0,
        67,0,255, 3,8,1, 131,7,255, 1,0,0, 3,1,0, 3,2,1,
    };
    LLVMFuzzerTestOneInput(tape, sizeof tape);
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        PrismArena *a = prism_arena_create(BLOCK);
        prism_arena_alloc_aligned(a, 1, 3);
        _exit(1);
    }
    int status;
    assert(waitpid(child, &status, 0) == child);
    assert(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
}
#endif
