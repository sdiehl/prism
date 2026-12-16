//! Bounded handler programs with independently computed output transcripts.
//! Each family has its own generated data, with one shared deterministic seed.
use super::Rng;
use std::fmt::Write as _;

pub const SEED: u64 = 0x6566_6665_6374_7321;
const MAX_EXTRA_STEPS: usize = 5;
const MAX_VALUE: usize = 20;
const SHIFT: usize = 1;
const RETURN_FACTOR: usize = 2;
const MASK_PERIOD: usize = 2;
const CLEANUP: usize = 99;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scenario {
    MaskedResume,
    NormalExit,
    EarlyExit,
}

pub const SCENARIOS: [Scenario; 3] = [
    Scenario::MaskedResume,
    Scenario::NormalExit,
    Scenario::EarlyExit,
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub scenario: Scenario,
    initial: usize,
    argument: usize,
    steps: Vec<usize>,
}

/// Round-robin families keep a short native sweep representative of the
/// longer lowered-Core sweep. Increasing the count preserves every prefix.
pub fn cases(count: usize) -> impl Iterator<Item = Case> {
    let mut rng = Rng::seeded(SEED);
    SCENARIOS
        .into_iter()
        .cycle()
        .take(count)
        .map(move |scenario| {
            let extra = rng.index(MAX_EXTRA_STEPS + 1);
            Case {
                scenario,
                initial: rng.index(MAX_VALUE),
                argument: rng.index(MAX_VALUE),
                steps: (0..extra).map(|_| rng.index(MAX_VALUE)).collect(),
            }
        })
}

impl Case {
    pub fn render(&self) -> String {
        match self.scenario {
            Scenario::MaskedResume => self.masked(),
            Scenario::NormalExit | Scenario::EarlyExit => self.cleanup(),
        }
    }

    fn masked(&self) -> String {
        let mut src = String::from(
            "effect Tick
  tick() : Int

effect Fork
  fork() : Int

fn reads() =
  let base = tick()
  println(base)
  let branch = fork()
  println(branch)
  let first = mask<Tick>(tick())
  println(first)
",
        );
        let mut sum = String::from("base + branch + first");
        for (i, step) in self.steps.iter().enumerate() {
            let read = if step.is_multiple_of(MASK_PERIOD) {
                "tick()"
            } else {
                "mask<Tick>(tick())"
            };
            writeln!(src, "  let v{i} = {read}\n  println(v{i})").unwrap();
            write!(sum, " + v{i}").unwrap();
        }
        let inner = self.argument;
        let outer = self.initial;
        writeln!(
            src,
            r"  {sum}

fn main() =
  let f =
    handle (handle handle reads() with {{
        fork() resume k => k({inner}) + k({inner} + {SHIFT}),
        return r => r
      }} with {{
        tick() resume k => k({inner}),
        return r => r
      }}) with
      tick() resume k => \(n) -> k(n)(n + {SHIFT})
      return r => \(n) -> r + n
  println(f({outer}))"
        )
        .unwrap();
        src
    }

    fn cleanup(&self) -> String {
        let mut src =
            String::from("effect Prompt\n  prompt(Int) : Int\n  stop(Int) : Int\n\nfn work() =\n");
        writeln!(
            src,
            "  let base = prompt({})\n  println(base)",
            self.initial
        )
        .unwrap();
        let mut sum = String::from("base + last");
        for (i, step) in self.steps.iter().enumerate() {
            writeln!(src, "  let v{i} = prompt({step})\n  println(v{i})").unwrap();
            write!(sum, " + v{i}").unwrap();
        }
        let op = if self.scenario == Scenario::EarlyExit {
            "stop"
        } else {
            "prompt"
        };
        let arg = self.argument;
        writeln!(
            src,
            "  let last = {op}({arg})
  println(last)
  {sum}

fn main() =
  let result =
    handle work() with
      prompt(i) resume k => k(i + {SHIFT})
      stop(i) resume _k => i
      return r => r * {RETURN_FACTOR}
      finally => println({CLEANUP})
  println(result)"
        )
        .unwrap();
        src
    }

    /// The state outside the fork advances across both resumes. The inner
    /// handler always returns the same value. The prefix executes only once.
    pub fn expected(&self) -> String {
        let mut output = String::new();
        let result = match self.scenario {
            Scenario::MaskedResume => {
                let mut state = self.initial;
                let mut sum = 0;
                writeln!(output, "{}", self.argument).unwrap();
                for branch in [self.argument, self.argument + SHIFT] {
                    writeln!(output, "{branch}\n{state}").unwrap();
                    sum += self.argument + branch + state;
                    state += SHIFT;
                    for step in &self.steps {
                        let value = if step.is_multiple_of(MASK_PERIOD) {
                            self.argument
                        } else {
                            let current = state;
                            state += SHIFT;
                            current
                        };
                        writeln!(output, "{value}").unwrap();
                        sum += value;
                    }
                }
                sum + state
            }
            Scenario::NormalExit | Scenario::EarlyExit => {
                let mut sum = self.initial + SHIFT;
                writeln!(output, "{sum}").unwrap();
                for input in &self.steps {
                    let value = input + SHIFT;
                    writeln!(output, "{value}").unwrap();
                    sum += value;
                }
                let answer = if self.scenario == Scenario::EarlyExit {
                    self.argument
                } else {
                    let last = self.argument + SHIFT;
                    writeln!(output, "{last}").unwrap();
                    RETURN_FACTOR * (sum + last)
                };
                writeln!(output, "{CLEANUP}").unwrap();
                answer
            }
        };
        writeln!(output, "{result}").unwrap();
        output
    }

    pub fn reductions(&self) -> Vec<Self> {
        let mut out = Vec::new();
        for i in 0..self.steps.len() {
            let mut shorter = self.clone();
            shorter.steps.remove(i);
            out.push(shorter);
        }
        if self.initial != 0 {
            out.push(Self {
                initial: 0,
                ..self.clone()
            });
        }
        if self.argument != 0 {
            out.push(Self {
                argument: 0,
                ..self.clone()
            });
        }
        for (i, value) in self.steps.iter().enumerate() {
            if *value != 0 {
                let mut simpler = self.clone();
                simpler.steps[i] = 0;
                out.push(simpler);
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Build,
    Model,
    Trace,
}

/// Keep the failing configuration and failure class fixed while shrinking.
pub fn minimize(
    case: &Case,
    compare: impl Fn(&Case) -> Result<(), (Failure, String)>,
) -> Option<(Case, Failure, String)> {
    let (kind, reason) = compare(case).err()?;
    let (minimal, reason) =
        super::shrink_with(case.clone(), reason, Case::reductions, |candidate| {
            compare(candidate)
                .err()
                .filter(|(class, _)| *class == kind)
                .map(|(_, message)| message)
        });
    Some((minimal, kind, reason))
}

pub fn check(
    index: usize,
    case: &Case,
    position: &str,
    compare: impl Fn(&Case) -> Result<(), (Failure, String)>,
) {
    let Some((minimal, kind, reason)) = minimize(case, compare) else {
        return;
    };
    panic!(
        "effect fuzz seed {SEED:#018x}, case {index}, {:?}, {position}, {kind:?}: {reason}\n\n{}",
        minimal.scenario,
        minimal.render()
    );
}
