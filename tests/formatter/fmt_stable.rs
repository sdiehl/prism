use crate::support::idempotent_format as fmt;
// A `stable` block prints as declared: rungs, then any converters, then the
// `migrations` table, one entry per line inside real braces. The migration table
// nests a further level and each direction of a `version(...)` route prints back
// as written. Layout idempotence (`format(format(x)) == format(x)`) rides along,
// and the canonical form is stable so `prism fmt` never churns the block.

#[test]
fn migrations_table_round_trips() {
    let src = "\
stable Save {
  V1 = { hero: String, depth: Int },
  V2 = { ..V1, fog: Int = 30 },
  V3 = { ..V2, mist: Int = 5 },
  migrations {
    V1 -> V2 = auto
    V2 -> V3 = version(upgrade = \\(s) -> Save { hero = s.hero, mist = 7 }, downgrade = auto)
    V1 -> V3 = auto
  }
}
";
    assert_eq!(fmt(src), src);
}

#[test]
fn migrations_coexist_with_inline_converters() {
    let src = "\
stable Order {
  V1 = { id: Int, qty: Int },
  V2 = { ..V1, qty: String },
  upgrade V1 -> V2 = { ..v1, qty = show(v1.qty) },
  downgrade V2 -> V1 = { ..v2, qty = 0 } drop_loss(qty),
  migrations {
    V1 -> V2 = version(upgrade = up, downgrade = down)
  }
}
";
    assert_eq!(fmt(src), src);
}

#[test]
fn preserves_public_stable_and_internal_comments() {
    let src = r"pub type Color =
  Red
  -- keep constructor
  | Blue

pub effect Zero
  -- keep operation
  zero() : Int

pub class Thing(a)
  -- keep method
  thing : (a) -> a

pub stable Save {
  V1 = { hero: String }
}
";
    let formatted = fmt(src);
    for needle in [
        "-- keep constructor",
        "-- keep operation",
        "-- keep method",
        "pub stable Save",
    ] {
        assert!(formatted.contains(needle), "{formatted}");
    }
}

#[test]
fn overflow_pattern_remains_a_float() {
    let formatted = fmt(r"fn classify(n) =
  match n of
    1e999 => 1
    _ => 0
");
    assert!(formatted.contains("1e999 =>"), "{formatted}");
}
