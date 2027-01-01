import Callbacks
import Bounded

namespace PrismExtract

variable {α β : Type}

theorem map_spec (f : α → β) (xs : List α) :
    Data.List.map f xs = xs.map f := by
  induction xs <;> simp_all [Data.List.map]

theorem filter_spec (p : α → Bool) (xs : List α) :
    Data.List.filter p xs = xs.filter p := by
  induction xs <;> simp_all [Data.List.filter, List.filter_cons]

theorem foldl_spec (f : β → α → β) (z : β) (xs : List α) :
    Data.List.foldl f z xs = xs.foldl f z := by
  induction xs generalizing z <;> simp_all [Data.List.foldl]

example : countdown 2 2 = .error .exhausted := rfl
example : countdown 3 2 = .ok 1 := rfl
example : read_at 1 (-1) = .error .bounds := rfl
example : read_at 1 1 = .error .bounds := rfl
example : read_at 1 0 = .ok 256 := rfl

end PrismExtract

open PrismExtract

def main : IO Unit := do
  IO.println (signed (-5))
  IO.println (transform [-3, 1, 2] 2)
  IO.println (text "é")
  for x in [read_at 1 0, countdown 3 2] do
    match x with
    | .ok n => IO.println n
    | .error _ => throw (IO.userError "unexpected stop")
