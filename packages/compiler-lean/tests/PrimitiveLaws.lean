import TextWords
import Divide

open PrismExtract

example : guarded.«#nonzero» x y := by
  intro fuel
  cases fuel with
  | zero => simp [guarded]
  | succ n =>
    by_cases h : y = 0 <;> simp [guarded, Except.bind, h]

example : ¬ signed_pair.«#nonzero» 7 0 := fun h => h 1 rfl
example : unsigned_pair 1 7 0 = .error .divisionByZero := rfl
example : signed_pair 1 (BitVec.ofInt 64 (-9223372036854775808)) (-1) =
    .ok (-9223372036854775808, 0) := rfl

example : decimal "  +18446744073709551616 " = some 18446744073709551616 := rfl
example : decimal "+-1" = none := rfl
example : decimal "1_2" = none := rfl

def main : IO Unit := do
  for i in [:256] do
    IO.println (single_byte i)
  IO.println (slice_bytes "Aé🌞" 2 6)
  IO.println (slice_chars "Aé🌞" 1 2)
  let bad := ByteArray.mk #[225, 128, 65]
  IO.println (decode_bytes bad)
  IO.println (valid_bytes bad)
  for bytes in [#[224, 159], #[237, 160, 128], #[244, 144, 128, 128], #[240, 159],
                #[240, 159, 140, 158], #[192, 175]] do
    let b := ByteArray.mk bytes
    IO.println (decode_bytes b)
    IO.println (valid_bytes b)
  IO.println (signed_shift (-8) 65)
  IO.println (unsigned_shift (-1) 65)
  IO.println (signed_order (-1))
  IO.println (unsigned_order (-1))
  IO.println (wrap 0)
  for s in ["  +18446744073709551616 ", "+-1", "1_2"] do
    IO.println (match decimal s with | some n => s!"Some({n})" | none => "None")
  let .ok (q, r) := signed_pair 1 (-7) 3 | throw (IO.userError "signed division")
  IO.println q
  IO.println r
  let .ok (u, v) := unsigned_pair 1 (-1) 2 | throw (IO.userError "unsigned division")
  IO.println u
  IO.println v
  let .ok n := guarded 1 8 0 | throw (IO.userError "untaken branch")
  IO.println n
