"""Make a separate phase probe for a frozen, single-file compiler."""
import argparse
from pathlib import Path
import subprocess

from frontend_passes import instrument_phases
import seed
import single_binary
import successor

# Count repeated frontend requests, including project configuration. In the
# effect-lowered program a C return need not coincide with completion of work.
# Start intervals when the next consumer gets control instead.
POINTS = [
    ("parse", "Frontend.Parser.parse_file_items"),
    ("parse", "Frontend.Parser.parse_source_items"),
    ("cache_read", "Driver.CheckedBuild.candidates"),
    ("library", "Infer.Project.infer_program"),
    ("environment", "Infer.Project.project_context"),
    ("resolution", "Infer.Project.solve_project"),
    ("reachability", "Infer.Project.link_inputs"),
    ("dependencies", "Infer.Project.checked_inputs"),
    ("check", "Infer.Project.check_group"),
    ("audit", "Infer.Project.finish_project"),
    ("prepare_core", "Infer.Project.emit_project"),
    ("elaborate", "Elaborate.elaborate_module"),
    ("config", "Driver.Configure.projection"),
    ("optimize", "Driver.Native.machine_module"),
    ("lower", "Lower.lower_module"),
    ("lift", "Lower.Lift.lift_terms"),
    ("ownership", "Ownership.Pipeline.own_selected"),
    ("emit", "Backend.Emit.generate"),
    ("render", "LLVM.Print.render"),
    ("cache_finish", "Infer.Project.import_outcome"),
    ("link", "Backend.Pipeline.link_ir"),
    ("slice", "Infer.Project.library_slice"),
    ("world", "Infer.Project.world_entry"),
    ("prelude", "Infer.Project.prelude_inputs"),
    ("graph_key", "Infer.CheckedGraph.topology"),
    ("reachability", "Infer.Project.module_context"),
    ("graph_walk", "Infer.Project.reachable_library"),
    ("hir", "Infer.HIR.build_hir"),
    ("headers", "Elaborate.header"),
    ("core_setup", "Elaborate.require_entry"),
    ("bodies", "Elaborate.materialize"),
    ("bodies", "Elaborate.function_body"),
    ("templates", "Core.Template.restore"),
    ("core_link", "Elaborate.link_methods"),
    ("core_link", "Elaborate.link_loops"),
    ("verify", "Core.Wire.verify_declarations"),
    ("optimize", "Driver.Native.schedule"),
    ("optimize", "Driver.Native.checked_pass"),
    ("layouts", "Elaborate.Types.layouts"),
    ("rules", "Elaborate.seed_rules"),
    ("providers", "Elaborate.providers"),
    ("declared_rules", "Elaborate.declared_rules"),
    ("optimize", "Core.Wire.verified_entries"),
]
NAMES = list(dict.fromkeys(["startup", *(name for name, _ in POINTS)]))


# Older probes keep the same counter positions with absent phases at zero.
OPTIONAL = {
    "Driver/CheckedBuild": {"cache_read", "cache_finish", "audit"},
    "Infer/CheckedGraph": {"graph_key", "graph_walk"},
    "Core/Template": {"templates"},
}


def transitions(source):
    absent = {phase for module, phases in OPTIONAL.items()
              if not (source / f"src/{module}.pr").exists() for phase in phases}
    for name, fn in POINTS:
        if name in absent or (fn == "Elaborate.materialize" and "templates" in absent):
            continue
        # Only close initial verification. Later reads and rechecks belong
        # to their respective optimization or lowering pass.
        if name == "layouts":
            # Validation builds small layouts too, while still checking.
            yield name, fn, ["elaborate"]
        elif name == "verify":
            yield name, fn, ["optimize"]
        elif name == "optimize" and fn != "Driver.Native.machine_module":
            yield name, fn, ["verify"]
        elif fn == "Infer.Project.module_context":
            # The cached planner visits library modules after hashing roots.
            # Project resolution also calls this function, before link_inputs.
            yield name, fn, ["graph_key"]
        else:
            yield name, fn, NAMES


def link(source, resources, work, ir, cc, *, groups=False):
    work.mkdir()
    instrument_phases(ir, work / "prism.ll", NAMES, [], transitions(source), groups=groups)
    seed.sources("runtime", work / "headers")
    probe = work / "probe.o"
    flags = ["-DPROFILE_GROUPS"] if groups else []
    subprocess.run([cc, "-O2", "-DPROFILE_CLOCK", "-DPROFILE_RESOURCES", *flags,
                    f"-DPASS_COUNT={len(NAMES)}", "-I", work / "headers",
                    "-c", Path(__file__).with_name("frontend_probe.c"), "-o", probe], check=True)
    return single_binary.link(source, resources, work, cc, 2, extra_objects=[probe])


def build(previous, work, *, groups=False):
    source = seed.ROOT
    resources = work / "resources"
    work.mkdir()
    successor.pinned_resources(resources, source)
    single_binary.emit(source, resources, work / "plain", previous, "clang", 2)
    return link(source, resources, work / "observed", work / "plain/prism.ll", "clang", groups=groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--groups", action="store_true",
                        help="measure checking by dependency group in the probe only")
    args = parser.parse_args()
    print(build(args.previous.resolve(), args.work.resolve(), groups=args.groups))
