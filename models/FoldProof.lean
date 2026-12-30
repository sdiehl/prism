import Observations
import ExtractedFold

open Prism

namespace Production

/-- Integer spellings at the helper boundary. -/
def tag : BinOp → String
  | .add => "Add"
  | .sub => "Sub"
  | .mul => "Mul"
  | .div => "Div"
  | .rem => "Rem"
  | .eq => "Eq"
  | .ne => "Ne"
  | .lt => "Lt"
  | .le => "Le"
  | .gt => "Gt"
  | .ge => "Ge"
  | _ => ""

/-- Only signed 63-bit results fit the immediate representation. -/
def encode : Option Rv → Option Literal
  | some (.int n) =>
    if decide (n ≥ -4611686018427387904)
    then if decide (n ≤ 4611686018427387903) then some (.int n) else none
    else none
  | some (.bool b) => some (.bool b)
  | _ => none

theorem immediate_spec (n : Int) : immediate n = encode (some (.int n)) := by
  simp only [immediate, fits, maximum, encode, show (0 : Int) - 4611686018427387903 - 1 =
    -4611686018427387904 by rfl]
  split <;> rfl

/-- Exact decisions include refusal on zero divisors and wide results. -/
theorem decisions
    (op : BinOp)
    (x y : Int) : fold (tag op) x y = encode (deltaR op (.int x) (.int y)) := by
  cases op <;> try rfl
  all_goals try exact immediate_spec _
  all_goals cases y with
              | ofNat n => cases n <;> first | rfl | exact immediate_spec _
              | negSucc n => exact immediate_spec _

def Literal.value : Literal → Value
  | .int n => .int n
  | .bool b => .bool b

private theorem encoded_int
    (n : Int)
    (lit : Literal)
    (h : encode (some (.int n)) = some lit) : lit = .int n := by
  simp only [encode] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact (Option.some.inj h).symm

/-- A successful replacement joins the original computation in one step. -/
theorem sound
    (Γ : Core)
    (env : Env)
    (stk : Stack)
    (op : BinOp)
    (x y : Int)
    (lit : Literal)
    (h : fold (tag op) x y = some lit) :
    observes Γ (.eval (.prim op (.int x) (.int y)) env, stk) =
      observes Γ (.eval (.ret lit.value) env, stk) := by
  rw [decisions] at h
  unfold encode at h
  split at h
  · next n he =>
      cases encoded_int n lit (by simpa only [encode] using h)
      exact observations_of_join (c := (.ret (.int n), stk))
              (Runs.one (by simp [step, atomEval, he]))
              (Runs.one rfl)
  · next b he =>
      cases h
      exact observations_of_join (c := (.ret (.bool b), stk))
              (Runs.one (by simp [step, atomEval, he]))
              (Runs.one rfl)
  · contradiction

/-- A certificate gives the exact prefix before the surrounding stack resumes. -/
theorem replay
    (Γ : Core)
    (env : Env)
    (stk : Stack)
    (src dst : Comp)
    (fuel : Nat)
    (h : run fuel Γ (.eval src env, stk) = run 1 Γ (.eval dst env, stk)) :
    observes Γ (.eval src env, stk) = observes Γ (.eval dst env, stk) := by
  have path := run_reachable fuel Γ (.eval src env, stk)
  rw [h] at path
  exact observations_of_join path (run_reachable 1 Γ _)

end Production
