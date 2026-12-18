// Expression-level line breaking. An over-width value expression breaks through
// the document engine into the expected house style:
// argument lists and collection literals go one element per line with a trailing
// comma (elements two indent units in, the closing delimiter one unit in), a
// call whose final argument is a delimited aggregate hugs, and an operator or
// `|>` chain breaks before each operator at the lowest precedence present. Each
// case checks the exact layout and asserts the three invariants the reflow rests
// on: the output reparses, formatting is idempotent, and the parsed meaning
// (span-stripped AST) is unchanged.

use rstest::rstest;

use super::assert_format_semantics;

#[derive(Clone, Copy, Debug)]
enum BreakCase {
    AggregateHug,
    NestedCallsNoStaircase,
    ListLiteral,
    TupleLiteral,
    OperatorChain,
    PipelineColumn,
    LowestPrecedenceChain,
    FittingCall,
}

impl BreakCase {
    const fn src(self) -> &'static str {
        match self {
            Self::AggregateHug => {
                r#"fn main() : Unit =
  let x = input(map_from_list([("neo", 3), ("trinity", 7), ("morpheus", 5), ("cypher", 2), ("tank", 9)]))
  ()
"#
            }
            Self::NestedCallsNoStaircase => {
                r"fn f() =
  process_frame(update_positions(apply_forces(compute_neighbors(w, r, n), g, d), dt), fi)
"
            }
            Self::ListLiteral => {
                r"fn main() : List(Int) =
  [alpha_one, bravo_two, charlie_three, delta_four, echo_five, foxtrot_six, golf_seven_x]
"
            }
            Self::TupleLiteral => {
                r"fn f() : Bool =
  (alpha_one_value, bravo_two_value, charlie_three_value, delta_four_value, echo_five_value)
"
            }
            Self::OperatorChain => {
                r"fn f() : Int =
  base_score(player) + bonus_for_streak(streak, multiplier) + penalty_for_time(elapsed_ms)
"
            }
            Self::PipelineColumn => {
                r"fn f() : World =
  world |> compute_neighbors(radius) |> apply_forces(gravity, damping) |> integrate(delta_t)
"
            }
            Self::LowestPrecedenceChain => {
                r"fn f() : Bool =
  length(xs) == length(ys) && length(ys) == length(zs) && length(zs) == length(final_ws)
"
            }
            Self::FittingCall => "fn f() : Int = process(a, b, c)\n",
        }
    }

    const fn want(self) -> &'static str {
        match self {
            Self::AggregateHug => {
                r#"fn main() : Unit =
  let x = input(map_from_list([
      ("neo", 3),
      ("trinity", 7),
      ("morpheus", 5),
      ("cypher", 2),
      ("tank", 9),
    ]))
  ()
"#
            }
            Self::NestedCallsNoStaircase => {
                r"fn f() =
  process_frame(
      update_positions(apply_forces(compute_neighbors(w, r, n), g, d), dt),
      fi,
    )
"
            }
            Self::ListLiteral => {
                r"fn main() : List(Int) =
  [
      alpha_one,
      bravo_two,
      charlie_three,
      delta_four,
      echo_five,
      foxtrot_six,
      golf_seven_x,
    ]
"
            }
            Self::TupleLiteral => {
                r"fn f() : Bool =
  (
      alpha_one_value,
      bravo_two_value,
      charlie_three_value,
      delta_four_value,
      echo_five_value,
    )
"
            }
            Self::OperatorChain => {
                r"fn f() : Int =
  base_score(player)
    + bonus_for_streak(streak, multiplier)
    + penalty_for_time(elapsed_ms)
"
            }
            Self::PipelineColumn => {
                r"fn f() : World =
  world
    |> compute_neighbors(radius)
    |> apply_forces(gravity, damping)
    |> integrate(delta_t)
"
            }
            Self::LowestPrecedenceChain => {
                r"fn f() : Bool =
  length(xs) == length(ys)
    && length(ys) == length(zs)
    && length(zs) == length(final_ws)
"
            }
            Self::FittingCall => "fn f() : Int = process(a, b, c)\n",
        }
    }
}

#[rstest]
fn expression_breaking_matches_pinned_layout(
    #[values(
        BreakCase::AggregateHug,
        BreakCase::NestedCallsNoStaircase,
        BreakCase::ListLiteral,
        BreakCase::TupleLiteral,
        BreakCase::OperatorChain,
        BreakCase::PipelineColumn,
        BreakCase::LowestPrecedenceChain,
        BreakCase::FittingCall
    )]
    case: BreakCase,
) {
    assert_format_semantics(case.src(), case.want());
}

#[test]
fn partial_handler_keeps_braces_and_roundtrips() {
    let source = r"effect E
  one() : Int
  two() : Int

fn run() : Int ! {E} =
  handle one() + two() with partial {
    one() resume k => k(1),
    return r => r
  }
";
    assert_format_semantics(source, source);
}

#[test]
fn transact_uses_layout_when_bound() {
    let src = r"fn main() =
  let r = transact let _ = balance -= 40 in let _ = stock -= 1 in let _ = guard(balance >= 0) in 1 else 0
  r
";
    let want = r"fn main() =
  let r =
    transact
      balance -= 40
      stock -= 1
      guard(balance >= 0)
      1
    else
      0
  r
";
    assert_format_semantics(src, want);
}
