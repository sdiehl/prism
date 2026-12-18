//! Call-shape, allocation and ownership oracles for direct native calls.
use crate::support::{
    counter_report, interpreted, leak_free, require_cc, TempDir, ALLOCATED_SUFFIX, ALLOC_STATS,
    CHECK_LEAKS,
};
#[cfg(feature = "mlir")]
use prism::build_mlir_on;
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

const PACKED: &str = r"
fn main() =
  let buf = ibuf_set(ibuf_new(4, 3i64), 1, 7i64)
  let v = ibuf_load2(buf, 1)
  let out = ibuf_store2(buf, 0, simd_iadd(v, v))
  println(ibuf_get(out, 0))
  println(ibuf_get(out, 1))
  println(ibuf_get(buf, 0))
";
const CHECKED: &str = r"
import Data.FlatArray (..)

fn main() =
  let xs = fa_set(fa_new(4, 2i64), 2, 9i64)
  let v = fa_iload_unaligned(xs, 1)
  let ys = fa_istore(xs, 0, v)
  let zs = fa_istore_unaligned(ys, 1, fa_iload(ys, 0))
  println(fa_get(xs, 1))
  println(fa_get(ys, 1))
  println(fa_get(zs, 1))
  println(fa_get(zs, 2))
  let f = fa_fstore(fa_new(2, 1.0), 0, simd_fsplat(7.5))
  println(simd_fextract(fa_fload_unaligned(f, 0), 1))
  println(succeeds(\() -> fa_iload(xs, 1)))
  println(succeeds(\() -> fa_istore(xs, 1, v)))
  println(succeeds(\() -> fa_iload_unaligned(xs, -1)))
  println(succeeds(\() -> fa_fstore_unaligned(f, 1, simd_fsplat(1.0))))
  println(succeeds(\() -> fa_fload(fa_new(0, 1.0), 0)))
  println(succeeds(\() -> fa_istore_unaligned(xs, 3, v)))
";
const OOB: &str = "buffer index out of bounds";
const PACKED_BYTES: &str = r#"
fn main() =
  let b = buf_of_string("xABCD")
  println(buf_load_u32_le(b, 1))
  println(buf_load_u32_le(buf_new(4, 255), 0))
  println(buf_load_u32_le(buf_new(4, 0), 0))
  println(buf_get(b, 0))
"#;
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
    for (opt, backend) in [
        (OptLevel::O0, BackendOpt::O0),
        (OptLevel::O2, BackendOpt::O2),
    ] {
        let mut cfg = crate::configured(opt, true);
        cfg.update_flags(|f| f.backend_opt = backend);
        for (src, expected) in [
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
