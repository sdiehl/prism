//! A shadow rewrite over verified input to the first late simplifier.
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use crate::core::opt::{OptLevel, OptimizationPlan, PassPipeline, PassStage};
use crate::core::typed::dead_let_probe::Probe;
use crate::core::typed::{
    branch_probe, inline, simplify, verify, EffectLowered, TypedCore, TypedLowering,
    UncheckedTypedCore, VerifiedStage, VerifyEnv,
};
use crate::driver::{lowered_front, with_prelude, Config};
use crate::resolve::default_roots;

const WORKER: &str = "target/coreprobe";
const REPS: usize = 500;
const SAMPLES: usize = 5;
const FIXTURE: &str = r"effect Ask
  ask() : Int

fn down(x : Int) =
  if x < 1 then
    0
  else
    down(x - 1)

fn main() =
  let _dead = 17
  let x = 4
  let answer =
    handle ask() with
      ask() resume k => k(down(x))
      return r => r
  let x = answer + 1
  println(x)
";

fn input(src: &str) -> TypedLowering {
    let mut cfg = Config::default().with_opt(OptLevel::O2);
    cfg.update_flags(|flags| flags.quiet = true);
    let pre = cfg
        .optimization_plan()
        .passes(PassStage::PreLowering, cfg.optimizer_options());
    let plan = PassPipeline::try_new(pre, Vec::new()).unwrap();
    let cfg = cfg.with_optimization_plan(OptimizationPlan::explicit(plan));
    let roots = default_roots(Path::new("packages/tc/src"));
    let (_, _, lowered) = lowered_front(&with_prelude(src), &roots, &cfg).unwrap();
    lowered
}

fn downstream(core: TypedCore<EffectLowered>, env: &VerifyEnv) -> TypedCore<EffectLowered> {
    let (next, _) = simplify(core.into_unchecked()).unwrap();
    let checked = verify(next, env).unwrap();
    verify(inline(checked).0, env).unwrap()
}

fn timed<T>(f: impl FnOnce() -> T) -> (Duration, T) {
    let start = Instant::now();
    let out = f();
    (start.elapsed(), out)
}

fn run(path: &Path, mode: &str, reps: usize, stats: bool) -> (Duration, String) {
    let mut cmd = Command::new(WORKER);
    cmd.arg(path).arg(mode).arg(reps.to_string());
    if stats {
        cmd.env("PRISM_ALLOC_STATS", "1")
            .env("PRISM_CHECK_LEAKS", "1");
    }
    let (elapsed, out) = timed(|| cmd.output().unwrap());
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(out.status.success(), "{err}");
    if stats {
        assert!(
            err.lines().any(|line| line == "prism: 0 cells leaked"),
            "{err}"
        );
        println!("{mode} {}", err.replace('\n', " "));
    }
    (elapsed, String::from_utf8(out.stdout).unwrap())
}

fn check(label: &str, src: &str) {
    let lowered = input(src);
    let core = lowered.core().clone();
    let env = lowered.env();
    let stage = VerifiedStage::check(core.into_unchecked(), env).unwrap();
    let (capture, probe) = timed(|| Probe::capture(stage));
    let (encode, bytes) = timed(|| probe.frame());
    let path = Path::new("target").join(format!("coreprobe-{label}.bin"));
    fs::write(&path, &bytes).unwrap();
    let expected = probe.oracle();
    assert_eq!(Some(&expected), Probe::edits(&bytes).as_ref());
    let (rust, ()) = timed(|| {
        for _ in 0..REPS {
            black_box(Probe::edits(black_box(&bytes)).unwrap());
        }
    });
    println!(
        "{label} bytes={} edits={} capture={capture:?} encode={encode:?} rust={:?}",
        bytes.len(),
        expected.len(),
        rust / u32::try_from(REPS).unwrap()
    );
    let (_, text) = run(&path, "rewrite", 1, true);
    let edits: Vec<usize> = text
        .strip_suffix("ok\n")
        .expect("bad worker result")
        .lines()
        .map(|s| s.parse().unwrap())
        .collect();
    assert_eq!(edits, expected);
    let (rebuild, out) = timed(|| probe.apply(&edits));
    let full = UncheckedTypedCore::new(out.functions().to_vec());
    let (verify_time, checked) = timed(|| out.verify().unwrap().into_core());
    let (full_time, reference) = timed(|| verify(full, env).unwrap());
    assert!(
        checked == reference,
        "incremental verification changed {label}"
    );

    let next = downstream(checked, env);
    assert!(
        next == downstream(lowered.core().clone(), env),
        "downstream Core mismatch: {label}"
    );
    println!("rebuild={rebuild:?} verify={verify_time:?} full={full_time:?}");
    for mode in ["load", "walk", "rewrite"] {
        let mut times = Vec::new();
        for _ in 0..SAMPLES {
            let (elapsed, output) = run(&path, mode, REPS, false);
            if mode == "rewrite" {
                assert_eq!(output, text);
            }
            times.push(elapsed);
        }
        times.sort();
        println!("{mode} batch={:?}", times[times.len() / 2]);
    }
}

#[test]
fn dead_let_projection_matches_scoped_oracle() {
    let lowered = input(FIXTURE);
    let original = lowered.core().clone();
    let storage = original.functions().as_ptr();
    let identity =
        Probe::capture(VerifiedStage::check(original.into_unchecked(), lowered.env()).unwrap())
            .apply(&[]);
    assert_eq!(storage, identity.functions().as_ptr());
    assert_eq!(identity.functions(), lowered.core().functions());
    let probe = Probe::capture(identity.verify().unwrap());
    let expected = probe.oracle();
    assert!(!expected.is_empty());
    assert_eq!(Probe::edits(&probe.frame()), Some(expected.clone()));
    let edited = probe.apply(&expected).verify().unwrap().into_core();
    assert_eq!(
        downstream(edited, lowered.env()),
        downstream(lowered.core().clone(), lowered.env())
    );
}

#[test]
#[ignore = "run with just coreprobe to build the native worker"]
fn native_core_probe() {
    check("fixture", FIXTURE);
    for (label, path) in [
        ("list", "lib/std/Data/List.pr"),
        ("tc", "packages/tc/src/Tc.pr"),
        ("bootstrap", "packages/tc/src/Bootstrap.pr"),
    ] {
        check(label, &fs::read_to_string(path).unwrap());
    }
}

const BRANCHES: &str = r"
fn choose(x : Bool) =
  if x then
    if true then 7 else 9
  else
    if false then 11 else 13

fn main() = println(choose(true) + choose(false))
";

#[test]
fn branch_worker_cannot_select_a_wrong_arm() {
    let lowered = input(BRANCHES);
    for bad in ["", "ok\n", "no\nyes\nkeep\nok\n", "unknown\nok\n"] {
        assert!(branch_probe::replay(lowered.core().clone(), |_| bad.into()).is_none());
    }
}

#[test]
#[ignore = "run with just coreprobe to build the native worker"]
fn native_core_probe_branches() {
    let path = Path::new("target/coreprobe-branches.bin");
    let lowered = input(BRANCHES);
    let (out, selected) = branch_probe::replay(lowered.core().clone(), |frame| {
        fs::write(path, frame).unwrap();
        run(path, "select", 1, true).1
    })
    .expect("worker must match the typed branch oracle");
    assert_eq!(selected, 2);
    let checked = verify(out, lowered.env()).unwrap();
    assert_eq!(
        downstream(checked, lowered.env()),
        downstream(lowered.core().clone(), lowered.env())
    );
}
