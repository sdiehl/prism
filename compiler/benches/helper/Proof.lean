import Reference
import Proposal

namespace PrismExtract

theorem equivalent {α : Type} (xs ys : List α) :
    candidate xs ys = Data.List.append xs ys := by
  induction xs with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h : candidate xs [] = xs := by cases xs <;> rfl
      exact congrArg (List.cons x) (h.symm.trans ih)
    | cons y ys => exact congrArg (List.cons x) ih

#print axioms equivalent
end PrismExtract
