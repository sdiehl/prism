import PageLaws

open PrismExtract PrismExtract.Solve Forest Unification

namespace Handler

-- A diagnostic may itself read the solver while formatting the error.
-- Quantify over every possible reply. No branch may return a value.
def AllLeaves (P : α → Prop) : Run α → Prop
  | .ok x => P x
  | .error _ | .op4 _ => True
  | .op0 _ _ k | .op1 _ k | .op2 _ k | .op3 _ _ k | .op5 _ k | .op6 _ k =>
      ∀ x, AllLeaves P (k x)

theorem through {m : Run α} {f : α → Run β} {P : α → Prop} {Q : β → Prop}
    (h : AllLeaves P m) (next : ∀ a, P a → AllLeaves Q (f a)) :
    AllLeaves Q (m.bind f) := by
  induction m with
  | ok => exact next _ h
  | error | op4 => trivial
  | _ => rw [«#Run».bind, «#Run».fold, AllLeaves]; rename_i ih; intro x; exact ih x (h x)

theorem branches {m : Run α} {f : α → Run β} {Q : β → Prop}
    (next : ∀ a, AllLeaves Q (f a)) : AllLeaves Q (m.bind f) := by
  induction m with
  | ok => exact next _
  | error | op4 => trivial
  | _ => rw [«#Run».bind, «#Run».fold, AllLeaves]; assumption

abbrev Never (m : Run α) := AllLeaves (fun _ => False) m

end Handler
