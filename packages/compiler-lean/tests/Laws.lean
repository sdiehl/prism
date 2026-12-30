import Lists
import Structures

namespace PrismExtract

-- A downstream proof refers to extracted definitions, never Core slot IDs.
theorem append_nil {α : Type} (xs : List α) : Data.List.append xs [] = xs := by
  induction xs with
    | nil => rfl
    | cons x xs ih => simp [Data.List.append, ih]

/-- Appending preserves the combined length for every element type. -/
theorem append_length
    {α : Type}
    (xs ys : List α) : (Data.List.append xs ys).length = xs.length + ys.length := by
  induction xs with
    | nil => simp [Data.List.append]
    | cons x xs ih => simp [Data.List.append, ih, Nat.succ_add]

/-- Reconstruct at every signed cutoff, including negative and oversized ones. -/
theorem take_drop
    {α : Type}
    (xs : List α)
    (n : Int) : Data.List.append (Data.List.take n xs) (Data.List.drop n xs) = xs := by
  induction xs generalizing n with
    | nil => simp [Data.List.take, Data.List.drop, Data.List.append]
    | cons x xs ih =>
      by_cases h : n ≤ 0
      · simp [Data.List.take, Data.List.drop, h, Data.List.append]
      · simp [Data.List.take, Data.List.drop, h, Data.List.append, ih]

theorem recombine_eq {α : Type} (n : Int) (xs : List α) : recombine n xs = xs := take_drop xs n

example : recombine (-1) [2, 3] = [2, 3] := by decide +kernel

example : recombine 1 [2, 3] = [2, 3] := by decide +kernel

example : recombine 5 [2, 3] = [2, 3] := by decide +kernel

example : swap_pair (true, 3) = (3, true) := rfl

example : increment 9 = 10 := rfl

example : keep_left 2 5 = 2 := rfl

example : classify (-5) = 5 := rfl

example : box_leaf 1 = Box.Wrap (Tree.Leaf 1) := rfl

example : size (Tree.Fork (singleton 2) (singleton 3)) = 2 := by decide +kernel

example : first_leaf (Tree.Fork (singleton 2) (singleton 3)) = some 2 := by decide +kernel

#print axioms append_nil
#print axioms append_length
#print axioms take_drop
#print axioms recombine_eq

end PrismExtract
