# Compare proposed test groupings with deterministic enumeration.
[group('measure')]
[positional-arguments]
group-search driver proposals output:
    python3 benches/group_search.py "$1" "$3" "$2"

# Run after just build and just schemes. Select rust, stage1, incremental, frontend or all.
[group('measure')]
benchmark phase="frontend" runs="3":
    PRISM_SCC_BACKEND={{backend}} python3 benches/bootstrap.py "{{phase}}" --runs "{{runs}}"

# Record cold builds, warm edits, program output and raw LLVM differences.
[group('measure')]
scoreboard *args: stage0
    PRISM="{{compiler}}" python3 benches/scoreboard.py {{args}}

# Compare clean compiler rebuilds across LLVM and both native allocators.
[group('measure')]
[positional-arguments]
compiler-scoreboard image output *args:
    python3 benches/compiler_scoreboard.py "$@"

# Attribute native driver instructions and cell requests on Darwin arm64.
[group('measure')]
[positional-arguments]
native-profile scoreboard runtime output *args:
    python3 benches/native_profile.py "$@"

# Compare seeds on the same frontend and driver, then run both installations.
[group('measure')]
assembly *args: stage0
    PRISM="{{compiler}}" python3 benches/assembly.py {{args}}

# Measure clean rebuilds of both tools from a frozen stage-two directory.
[group('measure')]
native-rebuild stage2 runs="5" opt="0" *args:
    python3 scripts/rebuild.py "{{stage2}}" --runs "{{runs}}" --opt "{{opt}}" {{args}}

# Attribute allocations in the installed native compiler on a frozen input.
[group('measure')]
bootstrap-sites stage2 *args:
    python3 benches/bootstrap_sites.py "{{stage2}}" {{args}}

# Reproduce a frontend allocation finding with four installed queries.
[group('measure')]
rebuild-evidence baseline image out *args:
    python3 benches/rebuild_evidence.py "{{baseline}}" "{{image}}" "{{out}}" {{args}}
