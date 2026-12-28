/* Included in a private copy of prism_mem.c. Each phase snapshot is
 * process-local, so children such as clang do not contribute instructions. */
#include <libproc.h>
#include <mach-o/dyld.h>
#include <unistd.h>
#include <sys/resource.h>
#include <execinfo.h>

enum { PHASE_LIMIT = 64, SITE_LIMIT = 1 << 18 };
typedef struct {
    uint64_t instructions, cycles, bytes, cells, inc, dec, visits;
} Metrics;
static Metrics phases[PHASE_LIMIT], previous;
static unsigned current;
static int started;

static Metrics read_metrics(void) {
    struct rusage_info_v4 r;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r)) abort();
    return (Metrics){r.ri_instructions, r.ri_cycles, prism_alloc_bytes,
                     prism_alloc_total, prism_rc_incs, prism_rc_decs, 0};
}

static void switch_phase(unsigned next) {
    if (next >= PHASE_LIMIT) abort();
    Metrics now = read_metrics(), *m = phases + current;
#define ACCUM(k) m->k += now.k - previous.k
    ACCUM(instructions);
    ACCUM(cycles);
    ACCUM(bytes);
    ACCUM(cells);
    ACCUM(inc);
    ACCUM(dec);
#undef ACCUM
    m->visits++;
    previous = now;
    current = next;
    started = 1;
}

void profile_marker(const char *s, long len) {
    if (len == 8 && !memcmp(s, "phase@", 6) && s[6] >= '0' && s[6] <= '9'
        && s[7] >= '0' && s[7] <= '9')
        switch_phase((s[6] - '0') * 10 + s[7] - '0');
}

#ifdef PROFILE_SITES
typedef struct {
    uintptr_t pc;
    unsigned phase;
    uint64_t requests, bytes, largest;
    void *example[8];
    int depth;
} Site;
static Site sites[SITE_LIMIT];
static unsigned used;
static uint64_t copies[PHASE_LIMIT][2], copied[PHASE_LIMIT][2];

void profile_push(long len, long cap) {
    int growth = len == cap;
    copies[current][growth]++;
    copied[current][growth] += len;
}

static void record_site(void *caller, size_t bytes) {
    uintptr_t pc = (uintptr_t)caller - 4;
    unsigned index = ((pc >> 2) ^ (current * 2654435761u)) % SITE_LIMIT;
    while (sites[index].pc && (sites[index].pc != pc || sites[index].phase != current))
        index = (index + 1) % SITE_LIMIT;
    Site *site = sites + index;
    if (!site->pc) {
        if (++used == SITE_LIMIT) abort();
        site->pc = pc;
        site->phase = current;
    }
    site->requests++;
    site->bytes += bytes;
    if (bytes > site->largest) site->largest = bytes;
    if ((site->requests & 0xfffff) == 0) {
        void *frames[18];
        int depth = backtrace(frames, 18);
        uintptr_t slide = _dyld_get_image_vmaddr_slide(0);
        fprintf(stderr, "trace %u %lx", current, pc - slide);
        for (int i = 0; i < depth; i++)
            fprintf(stderr, " %lx", (uintptr_t)frames[i] - slide - 4);
        fputc('\n', stderr);
    }
    if (bytes >= 4096 && !site->depth)
        site->depth = backtrace(site->example, 8);
}
#endif

__attribute__((destructor)) static void profile_dump(void) {
    if (!started) return;
    switch_phase(0);
    for (int i = 0; i < PHASE_LIMIT; i++) {
        Metrics m = phases[i];
        if (m.visits)
            fprintf(stderr, "phase %d %llu %llu %llu %llu %llu %llu %llu\n",
                    i, m.instructions, m.cycles, m.bytes, m.cells, m.inc, m.dec, m.visits);
    }
#ifdef PROFILE_SITES
    uintptr_t slide = _dyld_get_image_vmaddr_slide(0);
    for (int i = 0; i < PHASE_LIMIT; i++)
        fprintf(stderr, "push %d %llu %llu %llu %llu\n", i, copies[i][0], copied[i][0],
                copies[i][1], copied[i][1]);
    for (int i = 0; i < SITE_LIMIT; i++) {
        Site *s = sites + i;
        if (!s->pc) continue;
        fprintf(stderr, "site %u %lx %llu %llu %llu", s->phase, s->pc - slide,
                s->requests, s->bytes, s->largest);
        for (int j = 0; j < s->depth; j++)
            fprintf(stderr, " %lx", (uintptr_t)s->example[j] - slide - 4);
        fputc('\n', stderr);
    }
#endif
}
