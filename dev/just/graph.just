# Rebuild the complete split installation from an offline compiler graph.
graph-offline image="target/standalone" out="target/graph-offline":
    #!/usr/bin/env bash
    set -euo pipefail
    out="{{absolute_path(out)}}"
    seed="{{absolute_path(image)}}"
    runner=compiler/tests/project_offline.py
    mkdir "$out"
    python3 -B compiler/tests/project_roundtrip.py "$seed" --pack "$out/graph.tar"
    python3 -B "$runner" freeze "$seed" "$out/graph.tar" "$out/bundle" > "$out/root"
    python3 -B "$runner" tracked "$seed" "$out/tracked"
    python3 -B "$runner" rebuild "$out/bundle" "$(cat "$out/root")" "$out/recovered"
    python3 -B "$runner" compare "$out/tracked" "$out/recovered"

# Exercise review, independent import and rollback against a private graph.
graph-review graph="target/graph-offline" out="target/graph-review":
    python3 -Bu compiler/tests/graph_review.py "{{graph}}/bundle" "$(cat "{{graph}}/root")" "{{graph}}/recovered" "{{out}}"

# Reproduce an emitter allocation and export only the synthetic control.
graph-decision image="target/standalone" out="target/decision-witness":
    python3 -Bu compiler/benches/check_decision.py "{{image}}/bin/prism" --witness "{{out}}"

# Compare a checked graph proposal with the original and a forced reuse miss.
graph-rewrite image="target/standalone" out="target/graph-rewrite":
    python3 -Bu compiler/benches/check_rewrite.py "{{image}}/bin/prism" "{{out}}"

# Compare prior allocation claims at the same definition and structural site.
graph-history archive claim *earlier:
    python3 -B compiler/benches/reuse_judge.py history "{{archive}}" "{{claim}}" {{earlier}}

# Screen a retained proposal with reviewer-owned inputs and budgets.
graph-screen image archive claim out *args:
    python3 -Bu compiler/benches/reuse_judge.py "{{image}}/bin/prism" "{{archive}}" "{{claim}}" "{{out}}" {{args}}

# Open or resume an opt-in compiler draft. Arguments are relative to the repo.
graph-session session base image="target/standalone":
    cd compiler && "{{absolute_path(image)}}/bin/prism" draft "{{absolute_path(session)}}" "{{absolute_path(base)}}"
