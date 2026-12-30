import Tc.Soundness

/-! Executable witnesses for both unifiers. The kernel reduces each example,
including the concrete bindings and the reason for a rejected cycle. -/

namespace Prism.Tc.UnifyCases

private def bindsInt (n : Nat) : TcM Subst → Bool
  | .ok σ =>
    match σ.ty n with
      | some .int => true
      | _ => false
  | _ => false

private def rejects : TcM Subst → Bool
  | .error _ => true
  | _ => false

private def cycle : TcM Subst → Bool
  | .error (.occursTy ..) => true
  | _ => false

private def left := Row.extend "State" [.exist 0] (.extend "IO" [] .empty)

private def right := Row.extend "IO" [] (.extend "State" [.int] .empty)

/-- Two differently ordered rows force a concrete existential binding. -/
theorem state_binding : bindsInt 0 (unifyRow left right) = true := by decide +kernel

/-- The same binding must satisfy the argument, effect and result type. -/
theorem function_binding :
    bindsInt
      0 (unify
           (.fun [.exist 0] left (.con "Box" [.exist 0]))
           (.fun [.int] right (.con "Box" [.int]))) =
      true := by decide +kernel

-- An alias chain is solved in one simultaneous substitution.
private def chain := unify (.tuple [.exist 0, .exist 1]) (.tuple [.exist 1, .int])

example : bindsInt 0 chain && bindsInt 1 chain := by decide +kernel

example : bindsInt 3 (unify (.app (.var "f") .int) (.app (.var "f") (.exist 3))) := by
  decide +kernel

example : rejects (unify (.fun [.exist 0] left .unit) (.fun [.bool] right .unit)) := by
  decide +kernel

example : rejects (unify (.con "Box" [.int]) (.con "Bag" [.int])) := by decide +kernel

example : rejects (unify (.tuple [.int]) (.tuple [.int, .int])) := by decide +kernel

example : rejects (unify (.var "x") .int) := by decide +kernel

example : rejects (unify (.forallE "a" .int) (.forallE "a" .int)) := by decide +kernel

example : cycle (unify (.exist 0) (.con "Box" [.exist 0])) := by decide +kernel

example : cycle (unify (.tuple [.exist 0, .exist 1]) (.tuple [.exist 1, .fun [] left .int])) := by
  decide +kernel

-- Stable pairing matters when the same effect occurs twice.
private def masked := maskRow "State" [.bool] left

example : bindsInt 0 (unifyRow masked (maskRow "State" [.bool] right)) := by decide +kernel

example : rejects (unifyRow masked right) := by decide +kernel

example :
    rejects (unifyRow
               masked (.extend
                         "State"
                         [.int]
                         (.extend "State" [.bool] (.extend "IO" [] .empty)))) := by decide +kernel

example : rejects (unifyRow (.extend "State" [] .empty) (.extend "State" [.int] .empty)) := by
  decide +kernel

example : rejects (unifyRow (.var "r") (.var "r")) := by decide +kernel

example : rejects (unifyRow (.exist 0) .empty) := by decide +kernel

example : rejects (unify (.exist 1) (.fun [] (.exist 0) .int)) := by decide +kernel

end Prism.Tc.UnifyCases
