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
