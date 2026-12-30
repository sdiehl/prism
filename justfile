[default]
default:
    @just --list

# Build with an installed predecessor, using only pinned resources.
build previous out="target/standalone":
    python3 compiler/scripts/successor.py build "{{absolute_path(previous)}}" "{{absolute_path(out)}}"

test image="target/standalone":
    python3 compiler/tests/faults.py "{{absolute_path(image)}}"
    python3 compiler/tests/library_cases.py "{{absolute_path(image)}}" --source
    python3 compiler/tests/commands.py "{{absolute_path(image)}}"
    PRISM_HOST="{{absolute_path(image)}}/bin/prism" python3 scripts/behavior.py --group execution --opt 2

qualify image="target/standalone" out="target/qualification":
    python3 compiler/scripts/qualify_successor.py "{{absolute_path(image)}}" "{{absolute_path(out)}}" --levels 2 --backend-opt 2

package qualification="target/qualification":
    python3 compiler/scripts/release_image.py "{{absolute_path(qualification)}}" target/release-image
    python3 compiler/scripts/archive.py target/release-image/image target/dist
    cp target/release-image/image/build.json target/dist/
    python3 compiler/scripts/verify_archive.py target/dist
