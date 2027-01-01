import Arrays

namespace PrismExtract

variable {α : Type}

theorem fill_spec (n : Nat) (x : α) :
    filled 1 (Int.ofNat n) x = .ok (Array.replicate n x) := by
  simp [filled]

theorem replace_spec (xs : Array α) (i : Nat) (x : α) (h : i < xs.size) :
    replace 1 xs (Int.ofNat i) x = .ok (xs.set i x h) := by
  simp [replace, h]

theorem past_end (xs : Array α) (x : α) :
    replace 1 xs (Int.ofNat xs.size) x = .error .bounds := by
  simp [replace]

theorem push_pop (xs : Array α) (x : α) :
    shorten 1 (xs.push x) = .ok xs := by
  simp [shorten]

example : filled 1 (-1) "x" = .error .bounds := rfl
example : filled 1 0 "x" = .ok #[] := rfl
example : observe 2 1 (-1) = .error .bounds := rfl
example : observe 2 1 1 = .error .bounds := rfl
example : shorten 1 (#[] : Array String) = .error .bounds := rfl
example : observe 1 1 0 = .error .exhausted := rfl
example : observe 2 1 0 = .ok ("old", "new", 1) := rfl

end PrismExtract

def main : IO Unit := do
  for n in [1, 2] do
    match PrismExtract.observe 2 n (n - 1) with
    | .ok result => IO.println (repr result)
    | .error _ => throw (IO.userError "unexpected array stop")
