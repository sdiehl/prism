"""Profile a native-scan compiler rebuilding src/Compiler.pr on Darwin arm64.

Use a compiler-scoreboard directory as input. All probes live in a private
source copy and runtime. The measured compiler consumes a frozen worker reply.
"""
from pathlib import Path
import shutil
import subprocess
import os
import sys
import json
import argparse
from compiler_scoreboard import snapshot, environment, command, digest, counters

# Each marker starts a phase. Re-entering a phase accumulates across functions.
MARKS = {
    "Backend/Pipeline": [
        ("let parsed =", "JSON decode"),
        ("let raw = attempt", "Lift lowered IR"),
        ("match lowered of", "Ownership"),
    ],
    "Machine/Pipeline": [
        ("let m = lower_program", "Machine lowering"),
        ("match verify(m)", "Verification"),
        ("let selection =", "Selection"),
        ("let o = attempt", "Encoding"),
        ("let bytes =", "Mach-O symbols"),
        ("write_bytes(path", "Write object"),
        ("let _linked =", "Link and finish"),
    ],
    "Machine/Lower": [
        ("let entries = directs", "Lower entries"),
        ("let lambdas = lifteds", "Lower lambdas"),
        ("let applies =", "Dispatch and externs"),
    ],
    "Machine/Select": [
        ("let plan =", "Register allocation"),
        ("let slots = outgoing", "Selection"),
    ],
    "Machine/Object": [
        ("let (bytes, data) = constants", "Constants"),
    ],
    "Machine/MachO": [
        ("let with_text =", "Copy sections"),
        ("let with_relocs =", "Relocations"),
        ("copy(copy(with_relocs", "Copy tables"),
    ],
}
PHASES = ["Setup"] + list(dict.fromkeys(p for pairs in MARKS.values() for _, p in pairs))


def instrument(work):
    for module, pairs in MARKS.items():
        path = work / "src" / (module + ".pr")
        text = path.read_text()
        for anchor, phase in pairs:
            key = "\n  " + anchor
            if text.count(key) != 1:
                raise ValueError(f"expected one {anchor} in {path}")
            text = text.replace(key, f'\n  profile_tick("phase@{PHASES.index(phase):02}")' + key)
        path.write_text(text + """
fn profile_tick(s : String) : Unit =
  if str_len(s) == 0 then
    profile_tick(s)
  else
    ()
""")


def replace_once(text, key, new):
    if text.count(key) != 1:
        raise ValueError(f"expected one runtime anchor {key}")
    return text.replace(key, new)


def runtime(root, src, cc):
    mem = (src / 'prism_mem.c').read_text()
    # Expand the raw allocation into both public entry points so the PC
    # identifies the caller of prism_alloc, not its internal malloc call.
    mem = replace_once(mem, 'void *prism_cell_malloc(long n_words) {', '''
#ifdef PROFILE_SITES
static void record_site(void *, size_t);
#endif
static inline __attribute__((always_inline)) void *observed_malloc(long n_words, void *caller) {''')
    mem = replace_once(mem, 'prism_alloc_bytes += (long)bytes;', '''prism_alloc_bytes += (long)bytes;
#ifdef PROFILE_SITES
    record_site(caller, bytes);
#endif''')
    mem = replace_once(mem, 'void *prism_alloc(long n_words) {', '''
void *prism_cell_malloc(long n_words) {
    return observed_malloc(n_words, __builtin_return_address(0));
}
__attribute__((noinline)) void *prism_alloc(long n_words) {''')
    mem = replace_once(mem, 'long *p = prism_cell_malloc(n_words);',
                       'long *p = observed_malloc(n_words, __builtin_return_address(0));')
    string = (src / 'prism_string.c').read_text()
    string = replace_once(string, 'long prism_str_len(long a) {', '''
extern void profile_marker(const char *, long);
long prism_str_len(long a) {
    profile_marker(prism_str_data(a), prism_str_len_bytes(a));''')
    (root / 'mem.c').write_text(mem + '\n' + Path(__file__).with_suffix('.c').read_text())
    (root / 'string.c').write_text(string)
    buf = (src / 'prism_buffer.c').read_text()
    anchor = 'long ncap = len < cap ? cap : prism_ckd_grow(cap, 8);'
    (root / 'buffer.c').write_text(replace_once(buf, anchor, '''
    extern void profile_push(long, long);
    profile_push(len, cap);
    ''' + anchor))
    subprocess.run([cc, '-I', src, '-O2', '-c', 'buffer.c', '-o', 'buffer.o'], cwd=root, check=True)
    for name in ['string', 'mem', 'sites']:
        flags = ['-DPROFILE_SITES'] if name == 'sites' else []
        source = 'string.c' if name == 'string' else 'mem.c'
        subprocess.run([cc, '-I', src, '-O2', '-D_DARWIN_C_SOURCE', *flags, '-c', source, '-o', name + '.o'],
                       cwd=root, check=True)


def link(root, home, cc):
    lib = home / 'runtime'
    for name, obj in [('timing', 'mem.o'), ('allocations', 'sites.o')]:
        extra = ['buffer.o'] if name == 'allocations' else []
        subprocess.run([cc, 'project/compiler.o', obj, 'string.o', *extra, lib / 'libprism_rt.a',
                        lib / 'libprism_libm.a', '-lm', '-pthread', '-o', name], cwd=root, check=True)


def replay(root, tree, home, cc, name):
    # Path lengths can change how many cells the driver allocates during
    # setup. Use the same scratch path and archive each finished replay.
    work = root / 'replay'
    work.mkdir()
    exe = 'allocations' if name == 'sites' else 'timing'
    snapshot(tree, work / 'project')
    wrapper = work / 'worker'
    wrapper.write_text('''#!/bin/sh
set -eu
case "$1" in
    lowered) cat "$PROFILE_INPUT" ;;
    config) exec "$PRISM_HOME/bin/frontend" "$@" ;;
    *) exit 2 ;;
esac
''')
    wrapper.chmod(0o755)
    env = environment(home, work / 'project', cc, wrapper)
    env.update(PROFILE_INPUT=str(root / 'input.lowered'), PRISM_CHECK_LEAKS='1', PRISM_ALLOC_STATS='1')
    if name == 'sites':
        env['PRISM_RC_STATS'] = '1'
    print('Profiling', name, flush=True)
    with (work / 'log').open('wb') as log:
        subprocess.run(['/usr/bin/time', '-lp', '-o', work / 'time',
                        *command(root / exe, 'native-scan', 'compiler')],
                       cwd=work / 'project', env=env, stderr=log, check=True)
    work.rename(root / name)
    return digest(root / name / 'project/compiler')


def symbols(path):
    from bisect import bisect_right
    table = {}
    for line in subprocess.check_output(['nm', '-n', path], text=True).splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in ('t', 'T'):
            table[int(parts[0], 16)] = parts[2].removeprefix('_').removeprefix('prismfn_').replace('Zd', '.').replace('Zs', '$')
    starts = sorted(table)

    def locate(pc):
        addr = int(pc, 16)
        i = bisect_right(starts, addr) - 1
        if i < 0 or addr - starts[i] > 2**24:
            return 'external'
        return f'{table[starts[i]]}+0x{addr-starts[i]:x}'
    return locate


FIELDS = ['instructions', 'cycles', 'allocated_bytes', 'cells', 'rc_inc', 'rc_dec', 'visits']


def parse(log, locate=None):
    phases = {}
    sites = []
    for line in log.read_text().splitlines():
        if line.startswith('phase '):
            _, index, *values = line.split()
            name = PHASES[int(index)]
            phases[name] = dict(zip(FIELDS, map(int, values), strict=True))
        if line.startswith('site '):
            _, index, pc, requests, size, largest, *trace = line.split()
            sites.append(dict(phase=PHASES[int(index)], pc=pc, site=locate(pc),
                              requests=int(requests), allocated_bytes=int(size),
                              largest=int(largest), example=list(map(locate, trace))))
    if set(phases) != set(PHASES):
        raise ValueError(f'missing markers in {log}: {set(PHASES) - phases.keys()}')
    if locate:
        for name, row in phases.items():
            if sum(s['allocated_bytes'] for s in sites if s['phase'] == name) != row['allocated_bytes']:
                raise ValueError(f'unaccounted allocations in {name}')
        for key, value in counters(log).items():
            if sum(row[key] for row in phases.values()) != value:
                raise ValueError(f'inconsistent {key} total in {log}')
    if 'prism: 0 cells leaked' not in log.read_text():
        raise ValueError(f'missing clean leak check in {log}')
    return phases, sites


def details(log, locate):
    pushes, traces = {}, []
    for line in log.read_text().splitlines():
        if line.startswith('push '):
            _, index, *values = line.split()
            if any(map(int, values)):
                pushes[PHASES[int(index)]] = dict(zip(
                    ['shared', 'shared_bytes', 'growth', 'growth_bytes'], map(int, values), strict=True))
        elif line.startswith('trace '):
            _, index, pc, *stack = line.split()
            traces.append(dict(phase=PHASES[int(index)], site=locate(pc), stack=list(map(locate, stack))))
    return pushes, traces


def summarize(root, board):
    from statistics import median
    from compiler_scoreboard import read_time
    baseline = board['units']['compiler']['native-scan']
    expected = board['tools']['native-scan']['compiler']
    if digest(root / 'input.lowered') != baseline['lowered']['sha256']:
        raise ValueError('lowered program differs from the scoreboard')
    for name in ('clean1', 'clean2', 'sites'):
        if digest(root / name / 'project/compiler') != expected:
            raise ValueError(f'{name} failed to reproduce the native-scan compiler')
    locate = symbols(root / 'allocations')
    measured, sites = parse(root / 'sites/log', locate)
    pushes, traces = details(root / 'sites/log', locate)
    samples = []
    for name in ['clean1', 'clean2']:
        phases, _ = parse(root / name / 'log')
        total = sum(p['instructions'] for p in phases.values())
        external = read_time(root / name / 'time')['instructions']
        if not external or abs(total - external) > external * 0.01:
            raise ValueError(f'phase total {total} disagrees with time {external}')
        for phase, row in phases.items():
            for k in ('allocated_bytes', 'cells', 'visits'):
                # Executable and scratch paths differ between passes. Only
                # setup and the linker command allocate those path strings.
                if k == 'allocated_bytes' and phase in ('Setup', 'Link and finish'):
                    continue
                if row[k] != measured[phase][k]:
                    raise ValueError(f'{phase} has different {k} in {name}')
        samples.append(phases)
    for name, row in measured.items():
        for key in ('instructions', 'cycles'):
            row[key] = median(r[name][key] for r in samples)
    result = dict(compiler_sha256=expected, input_sha256=digest(root / 'input.lowered'),
                  source_sha256=board['source_sha256'], phases=measured, clean=samples,
                  baseline=baseline['median']['driver_instructions'], sites=sites,
                  buffer_pushes=pushes, traces=traces)
    (root / 'profile.json').write_text(json.dumps(result, indent=2) + '\n')
    summary = markdown(result)
    (root / 'profile.md').write_text(summary)
    print(summary)


def markdown(data):
    rows = data['phases']
    total = sum(r['instructions'] for r in rows.values())
    base = data['baseline']
    lines = ['# Native ARM64 compiler profile', '',
             'The native-scan compiler rebuilds `src/Compiler.pr` from frozen lowered IR. '
             'All three replays reproduce the original executable and report zero leaked cells.', '',
             f"Source fingerprint `{data['source_sha256']}`", '',
             f'{total / 1e9:.2f} billion driver instructions versus {base / 1e9:.2f} billion '
             f'on the original scoreboard ({100*(total/base-1):+.2f}%). '
             'Instructions and cycles are medians of two runs with inline RC enabled. '
             'The driver excludes external processes. RC counts and allocation sites come from a separate replay.', '',
             '| Phase | Ginst | Share | Gcycles | GiB requested | M cells | M retains | M releases |',
             '|---|---:|---:|---:|---:|---:|---:|---:|']
    for name, row in sorted(rows.items(), key=lambda item: -item[1]['instructions']):
        lines.append(f"| {name} | {row['instructions']/1e9:.3f} | {100*row['instructions']/total:.2f}% | "
                     f"{row['cycles']/1e9:.3f} | {row['allocated_bytes']/2**30:.3f} | "
                     f"{row['cells']/1e6:.2f} | {row['rc_inc']/1e6:.2f} | {row['rc_dec']/1e6:.2f} |")
    lines += ['', 'Selection excludes the scan allocator. Encoding includes branch fixups. '
              'Relocations covers writing Mach-O relocation records. Phase boundaries include '
              'cleanup and marker overhead. Effect dispatch and RC run within these phases.', '']
    lines += ['## Buffer copies on push', '',
              '| Phase | Shared with spare capacity | GiB copied | Full buffer | GiB copied |',
              '|---|---:|---:|---:|---:|']
    for name, r in data['buffer_pushes'].items():
        lines.append(f"| {name} | {r['shared']:,} | {r['shared_bytes']/2**30:.4f} | "
                     f"{r['growth']:,} | {r['growth_bytes']/2**30:.4f} |")
    lines += ['', 'These sizes count the live payload copied by `prism_buf_push`, excluding unused capacity.', '']
    for key, title in [('allocated_bytes', 'bytes'), ('requests', 'request count')]:
        lines += [f'## Largest sites by {title}', '',
                  '| Phase | Allocation call | GiB requested | Requests | Largest bytes |',
                  '|---|---|---:|---:|---:|']
        for s in sorted(data['sites'], key=lambda r: -r[key])[:12]:
            lines.append(f"| {s['phase']} | `{s['site']}` | {s['allocated_bytes']/2**30:.3f} | "
                         f"{s['requests']:,} | {s['largest']:,} |")
        lines += ['']
    lines += ['Sites are immediate allocation callers and byte offsets in the profiled executable. '
              'The JSON includes example stacks for requests of at least 4 KiB and a stack every '
              '1,048,576 requests per phase and site. Requested bytes '
              'include cell cache hits and raw string and integer storage. The runtime cell counter '
              'counts only prism_alloc calls. Neither metric measures peak live memory.', '']
    return '\n'.join(lines)


def main():
    import platform
    from compiler_scoreboard import tree_digest
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scoreboard', type=Path)
    parser.add_argument('runtime', type=Path, help='matching Prism runtime C source directory')
    parser.add_argument('output', type=Path, help='new directory for probes and results')
    parser.add_argument('--lowered', type=Path, help='reuse a matching saved dump lowered')
    args = parser.parse_args()
    if sys.platform != 'darwin' or platform.machine() != 'arm64':
        parser.error('requires Darwin arm64 process instruction counters')
    cc = shutil.which(os.environ.get('PRISM_CC', 'clang'))
    if not cc:
        parser.error('clang required')
    base, root = args.scoreboard.resolve(), args.output.resolve()
    board = json.loads((base / 'scoreboard.json').read_text())
    home = base / 'seed' if (base / 'seed').exists() else base
    root.mkdir(parents=True)
    tree = root / 'tree'
    snapshot(base / 'tree', tree)
    if tree_digest(tree) != board['source_sha256']:
        parser.error('source snapshot changed')
    for name, expected in board['inputs'].items():
        if tree_digest(home / name) != expected:
            parser.error(f'scoreboard {name} changed')
    runtime(root, args.runtime.resolve(), cc)
    work = root / 'project'
    snapshot(tree, work)
    reply = root / 'input.lowered'
    if args.lowered:
        shutil.copyfile(args.lowered, reply)
    else:
        tools = base / 'hosts/native-scan'
        with reply.open('wb') as out:
            subprocess.run([tools / 'compiler', 'dump', 'lowered', '-O1', 'src/Compiler.pr'],
                           cwd=work, env=environment(home, work, cc, tools / 'frontend'),
                           stdout=out, check=True)
    if digest(reply) != board['units']['compiler']['native-scan']['lowered']['sha256']:
        parser.error('wrong lowered program')
    instrument(work)
    print('Building instrumented driver', flush=True)
    subprocess.run(command(home / 'bin/compiler', 'native-scan', 'compiler') + ['--save-temps'],
                   env=environment(home, work, cc, home / 'bin/frontend'), cwd=work, check=True)
    link(root, home, cc)
    for name in ('clean1', 'sites', 'clean2'):
        if replay(root, tree, home, cc, name) != board['tools']['native-scan']['compiler']:
            raise ValueError(f'output mismatch in {name}')
    summarize(root, board)


if __name__ == '__main__':
    main()
