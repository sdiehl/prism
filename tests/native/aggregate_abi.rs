//! Call-shape, allocation and ownership oracles for direct native calls.
use crate::support::{
    counter_report, interpreted, leak_free, require_cc, TempDir, ALLOCATED_SUFFIX, ALLOC_STATS,
    CHECK_LEAKS,
};
#[cfg(feature = "mlir")]
use prism::build_mlir_on;
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
use prism::codegen::rt::cc;
use prism::error::Error;
use prism::{build_on, default_roots, dump_on, BackendOpt, Config, DumpPhase, OptLevel, Root};
use std::path::Path;
use std::process::Command;

const PRODUCT: &str = include_str!("../../examples/fixtures/compiler/unboxed_cross.pr");
const VECTOR: &str = include_str!("../../examples/fixtures/compiler/vec128_cross.pr");
const NESTED: &str = r"
fn pair(x : Int, y : Int) : #{ c : Int, d : Int } = #{ c = y, d = x }
fn make(x : Int, t : #{ c : Int, d : Int }) : #{ a : Int, b : #{ c : Int, d : Int } } =
  #{ a = x, b = t }
fn total(t : #{ a : Int, b : #{ c : Int, d : Int } }) : Int =
  t.#a + t.#b.#c + t.#b.#d
fn main() = println(total(make(3, pair(3, 4))) + total(make(1, pair(1, 2))))
";
const VECTOR_RESULT: &str = r"
fn twice(v : F64x2) : F64x2 = simd_fadd(v, v)
fn main() =
  let x = twice(simd_fsplat(3.5))
  let y = twice(x)
  println(simd_fextract(y, 1))
";

const INLINE_NESTED: &str = r"
fn nested(x : Int, y : Int) : #{ a : Int, b : #{ c : Int, d : Int } } =
  #{ a = x, b = #{ c = y, d = x } }
fn total(t : #{ a : Int, b : #{ c : Int, d : Int } }) : Int =
  t.#a + t.#b.#c + t.#b.#d
fn main() = println(total(nested(3, 4)) + total(nested(1, 2)))
";

const FOUR_FLOAT: &str = r"
fn vplus(a : F32x4, b : F32x4) : F32x4 = simd_fmax4(simd_fadd4(a, b), b)
fn main() =
  let x = simd_fsplat4(1.5)
  let y = vplus(x, x)
  println(simd_fextract4(vplus(x, y), 3))
";

const TWO_INT: &str = r"
fn mix64(a : I64x2, b : I64x2) : I64x2 = simd_ixor(simd_iadd(a, b), b)
fn main() =
  let x = simd_isplat(9)
  let y = mix64(x, x)
  println(simd_iextract(mix64(x, y), 1))
";

const FOUR_INT: &str = r"
fn mix(a : I32x4, b : I32x4) : I32x4 = simd_ixor4(simd_iadd4(a, b), b)
fn main() =
  let x = simd_isplat4(2147483647)
  let y = mix(x, x)
  println(simd_iextract4(mix(x, y), 2))
";

const PACKED: &str = include_str!("../fixtures/programs/unformatted/aggregate_abi/packed.pr");
const CHECKED: &str = include_str!("../fixtures/programs/unformatted/aggregate_abi/checked.pr");
const OOB: &str = "buffer index out of bounds";
const PACKED_BYTES: &str = r#"
fn main() =
  let b = buf_of_string("xABCD")
  println(buf_load_u32_le(b, 1))
  println(buf_load_u32_le(buf_new(4, 255), 0))
  println(buf_load_u32_le(buf_new(4, 0), 0))
  println(buf_get(b, 0))
"#;
const RANGE_LOOP: &str = include_str!("../cases/perf/range_loop.pr");
const SAMPLES: &str = include_str!("../../docs/examples/packed.pr");

type Build = fn(&str, &[Root], &Path, &Config) -> Result<(), Error>;

fn check(phase: DumpPhase, build: Build) {
    require_cc();
    let scratch = TempDir::new("aggregate", phase.as_str());
    let bin = scratch.join("run");
    let roots = default_roots(Path::new("."));
    for (len, offset) in [(3, "0"), (4, "-1"), (4, "1"), (4, "18446744073709551616")] {
        let full = prism::with_prelude(&format!(
            "fn main() = println(buf_load_u32_le(buf_new({len}, 0), {offset}))\n"
        ));
        let err = prism::interpret(&full).expect_err("invalid packed load");
        assert!(err.to_string().contains(OOB), "{err}");
        build(&full, &roots, &bin, &crate::configured(OptLevel::O2, true)).unwrap();
        let out = Command::new(&bin).output().unwrap();
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(OOB), "{phase:?}: {stderr}");
    }
    let reduction = include_str!("../cases/perf/tensor_bounds.pr");
    let product = include_str!("../cases/perf/matmul_bounds.pr");
    for (program, geometry) in [
        "0, 0, 1",
        "-1, 1, 2",
        "0, 2, 3",
        "0, 18446744073709551616, 1",
        "0, 4611686018427387903, 4",
    ]
    .map(|geometry| (reduction, geometry))
    .into_iter()
    .chain([
        (product, "2, 2, 3"),
        (product, "3, 2, 2"),
        (product, "-2, 2, 2"),
        (product, "2, 18446744073709551616, 2"),
        (product, "4611686018427387903, 4, 1"),
    ]) {
        let full = prism::with_prelude(&program.replace("__GEOMETRY__", geometry));
        assert!(prism::interpret(&full)
            .unwrap_err()
            .to_string()
            .contains(OOB));
        build(&full, &roots, &bin, &crate::configured(OptLevel::O2, true)).unwrap();
        let out = Command::new(&bin).output().unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains(OOB));
    }
    for index in [-1, 4] {
        let full = prism::with_prelude(&format!(
            r"fn main() =
  let b = tbuf_new(4, 1.0)
  println(42)
  println(tbuf_get(b, {index}) + 1.0)
"
        ));
        assert!(prism::interpret(&full)
            .unwrap_err()
            .to_string()
            .contains(OOB));
        for opt in [OptLevel::O0, OptLevel::O2] {
            build(&full, &roots, &bin, &crate::configured(opt, true)).unwrap();
            let out = Command::new(&bin).output().unwrap();
            assert!(!out.status.success());
            assert_eq!(out.stdout, b"42\n");
            assert!(String::from_utf8_lossy(&out.stderr).contains(OOB));
        }
    }
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::O2, BackendOpt::O2),
    ] {
        let mut cfg = crate::configured(opt, true);
        cfg.update_flags(|f| f.backend_opt = backend);
        for (src, expected) in [
            (RANGE_LOOP, "19.5\n0\n"),
            (PACKED_BYTES, "1145258561\n4294967295\n0\n120\n"),
            (SAMPLES, "3.5\n0\n7\n"),
            (
                CHECKED,
                "2\n9\n2\n9\n7.5\nfalse\nfalse\nfalse\nfalse\nfalse\nfalse\n",
            ),
        ] {
            let full = prism::with_prelude(src);
            assert_eq!(interpreted(&full), expected);
            build(&full, &roots, &bin, &cfg).unwrap();
            let out = Command::new(&bin).env(CHECK_LEAKS, "1").output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() && leak_free(&stderr),
                "{phase:?} {opt:?}: {stderr}"
            );
            assert_eq!(out.stdout, expected.as_bytes());
        }
        let ir = dump_on(phase, &prism::with_prelude(RANGE_LOOP), &roots, &cfg).unwrap();
        for slow in ["prism_rt_int_add", "prism_tbuf_get"] {
            let has_call = ir
                .lines()
                .any(|line| line.contains("call ") && line.contains(slow));
            assert_eq!(has_call, opt == OptLevel::O0, "{phase:?} {opt:?}: {slow}");
        }
        for (src, targets, cells) in [
            (PACKED, &[][..], 7),
            (INLINE_NESTED, &["nested"][..], 0),
            (FOUR_FLOAT, &["vplus"][..], 2),
            (TWO_INT, &["mix64"][..], 2),
            (FOUR_INT, &["mix"][..], 2),
            (PRODUCT, &["polar", "norm2"][..], 11),
            (VECTOR, &["dot2"][..], 10),
            (NESTED, &["pair", "make", "total"][..], 0),
            (VECTOR_RESULT, &["twice"][..], 2),
        ] {
            let ir = dump_on(phase, src, &roots, &cfg).unwrap();
            if src == PACKED {
                for name in ["prism_tbuf_read_pair", "prism_tbuf_write_pair"] {
                    assert!(
                        ir.lines()
                            .any(|line| line.contains("call ") && line.contains(name)),
                        "{phase:?} {opt:?}: {name}"
                    );
                }
            }
            for name in targets {
                let target = format!("@prismwide_{name}(");
                assert!(
                    ir.lines()
                        .any(|line| line.contains("call ") && line.contains(&target)),
                    "{phase:?} {opt:?} missing direct {name} call"
                );
            }
            build(src, &roots, &bin, &cfg).unwrap();
            let out = Command::new(&bin)
                .env(CHECK_LEAKS, "1")
                .env(ALLOC_STATS, "1")
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() && leak_free(&stderr),
                "{targets:?} {opt:?}: {stderr}"
            );
            assert_eq!(out.stdout, interpreted(src).as_bytes(), "{targets:?}");
            assert_eq!(
                counter_report(&stderr, ALLOCATED_SUFFIX),
                Some(cells),
                "{targets:?} {phase:?} {opt:?}"
            );
        }
    }
}
#[test]
fn llvm_direct_aggregates() {
    check(DumpPhase::Llvm, build_on);
}
#[cfg(feature = "mlir")]
#[test]
fn mlir_direct_aggregates() {
    check(DumpPhase::Mlir, build_mlir_on);
}

// Inspect the actual input to the native optimizer. Both renderers should
// expose a scalar loop that the ordinary LLVM pipeline can widen at O2.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
fn vectorized_updates(extension: &str, build: Build) {
    require_cc();
    let scratch = TempDir::new("vectorize", extension);
    let roots = default_roots(Path::new("."));
    let mut cfg = crate::configured(OptLevel::O2, true);
    cfg.update_flags(|flags| {
        flags.backend_opt = BackendOpt::O2;
        flags.scc_backend = false;
    });
    let (jacobi, _) = include_str!("../../examples/stencil.pr")
        .split_once("fn main()")
        .unwrap();
    let (solver, _) = include_str!("../../examples/heat.pr")
        .split_once("fn main()")
        .unwrap();
    for (name, src, arithmetic) in [
        (
            "grid",
            format!("{solver}{}", include_str!("../cases/perf/grid_heat.pr")),
            "fadd",
        ),
        (
            "heat",
            format!("{jacobi}{}", include_str!("../cases/perf/heat.pr")),
            "fadd",
        ),
        (
            "stencil",
            include_str!("../cases/perf/stencil.pr").replace("__N__", "67"),
            "fadd",
        ),
        (
            "lu",
            include_str!("../cases/perf/flat_lu.pr").replace("100", "33"),
            "fsub",
        ),
    ] {
        let bin = scratch.join(name);
        let full = prism::with_prelude(&src);
        build(&full, &roots, &bin, &cfg).unwrap();
        let out = Command::new(&bin).env(CHECK_LEAKS, "1").output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && leak_free(&stderr),
            "{name}: {stderr}"
        );
        assert_eq!(out.stdout, interpreted(&full).as_bytes(), "{name}");
        if name == "grid" {
            let invalid = full.replace("solve(1.0, 0.01)", "solve(1.0 / 0.0, 0.01)");
            let error_bin = scratch.join("invalid-boundary");
            build(&invalid, &roots, &error_bin, &cfg).unwrap();
            let failed = Command::new(&error_bin)
                .env(CHECK_LEAKS, "1")
                .output()
                .unwrap();
            assert!(failed.status.success() && leak_free(&String::from_utf8_lossy(&failed.stderr)));
            assert_eq!(failed.stdout, b"Boundary must be finite\n");
            assert_eq!(failed.stdout, interpreted(&invalid).as_bytes());
        }
        if name == "heat" {
            assert_eq!(
                out.stdout,
                include_bytes!("../cases/perf/heat.stdout").as_slice()
            );
        }
        let optimized = Command::new(cc())
            .args(["-O2", "-ffp-contract=off", "-S", "-emit-llvm", "-o", "-"])
            .arg(bin.with_extension(extension))
            .output()
            .unwrap();
        assert!(
            optimized.status.success(),
            "{}",
            String::from_utf8_lossy(&optimized.stderr)
        );
        let ir = String::from_utf8(optimized.stdout).unwrap();
        for op in ["fmul", arithmetic, "store"] {
            let needle = format!("{op} <");
            assert!(
                ir.lines()
                    .any(|line| line.contains(&needle) && line.contains(" x double>")),
                "{name}: no vector {op}"
            );
        }
        assert!(!ir.contains("llvm.fma.") && !ir.contains("llvm.fmuladd."));
    }
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
#[test]
fn llvm_vectorizes_updates() {
    vectorized_updates("bc", build_on);
}

#[cfg(all(feature = "mlir", any(target_arch = "aarch64", target_arch = "x86_64")))]
#[test]
fn mlir_vectorizes_updates() {
    vectorized_updates("ll", build_mlir_on);
}
