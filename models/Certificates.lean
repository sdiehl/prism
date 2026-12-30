import Observations

/-
These hand-written examples prove results for the displayed machine terms.
They do not certify the compiler or the JSON decoder. compare.py checks
live fixture exports separately against native execution.
-/
namespace Prism.Cert

-- Programs, as the erased essence of each fixture. `Γ0` is the empty function
-- environment, for the cases whose whole body is inlined into the query.
def Γ0 : Core := ⟨[]⟩

def incΓ : Core := ⟨[⟨"inc", ["n"], .prim .add (.var "n") (.int 1)⟩]⟩

def factΓ : Core := ⟨[⟨"fact", ["n"],
  .bind (.prim .le (.var "n") (.int 1)) "c"
    (.ite (.var "c")
      (.ret (.int 1))
      (.bind (.prim .sub (.var "n") (.int 1)) "m"
        (.bind (.call "fact" [.var "m"]) "r"
          (.prim .mul (.var "n") (.var "r")))))⟩]⟩

def askBody : Comp :=
  .handle
    (.bind (.doOp "ask" [.unit]) "x" (.prim .add (.var "x") (.int 1)))
    (some "x") (some (.ret (.var "x")))
    [.mk "ask" ["u"] "k" (.app (.ret (.var "k")) [.int 5])]

def multishotBody : Comp :=
  .handle
    (.bind (.doOp "coin" [.unit]) "x" (.ite (.var "x") (.ret (.int 1)) (.ret (.int 0))))
    (some "r") (some (.ret (.var "r")))
    [.mk "coin" ["u"] "k"
      (.bind (.app (.ret (.var "k")) [.bool true]) "a"
        (.bind (.app (.ret (.var "k")) [.bool false]) "b"
          (.prim .add (.var "a") (.var "b"))))]

def abortBody : Comp :=
  .handle
    (.bind (.doOp "abort" [.int 99]) "x" (.prim .add (.var "x") (.int 1)))
    (some "r") (some (.ret (.var "r")))
    [.mk "abort" ["code"] "k" (.ret (.var "code"))]

-- Expected outputs: exactly the value `prism run fixtures/<name>.pr` printed.
def output_inc : Conf := (.ret (.int 42), [])
def output_mul : Conf := (.ret (.int 42), [])
def output_vec : Conf := (.ret (.data "Vec2" 0 [.int 9, .int 4]), [])
def output_tup : Conf := (.ret (.tuple [.int 1, .int 2]), [])
def output_ite : Conf := (.ret (.int 1), [])
def output_fact : Conf := (.ret (.int 720), [])
def output_ask : Conf := (.ret (.int 6), [])
def output_multishot : Conf := (.ret (.int 1), [])
def output_abort : Conf := (.ret (.int 99), [])

-- Pure core: arithmetic, a called function, constructor + case, tuples, if.
/-- The checked `inc` example really runs to the recorded certificate output. -/
theorem inc : run 100 incΓ (load (.call "inc" [.int 41])) = output_inc := rfl
/-- The checked multiplication example really runs to the recorded output. -/
theorem mul : run 100 Γ0 (load (.prim .mul (.int 6) (.int 7))) = output_mul := rfl
/-- The checked vector-pattern example really runs to the recorded output. -/
theorem vec : run 100 Γ0 (load (.case (.ctor "Vec2" 0 [.int 3, .int 4])
  [(.ctor "Vec2" [.var "x", .var "y"], .ret (.ctor "Vec2" 0 [.int 9, .var "y"]))])) = output_vec := rfl
/-- The checked tuple example really runs to the recorded output. -/
theorem tup : run 100 Γ0 (load (.ret (.tuple [.int 1, .int 2]))) = output_tup := rfl
/-- The checked conditional example really runs to the recorded output. -/
theorem ite : run 100 Γ0 (load (.ite (.bool true) (.ret (.int 1)) (.ret (.int 2)))) = output_ite := rfl

-- Effect fragment: self-recursion, and handlers that resume once (ask), twice
-- (multishot), or discard the continuation entirely (abort).
/-- The checked factorial example really runs to the recorded output. -/
theorem fact : run 500 factΓ (load (.call "fact" [.int 6])) = output_fact := rfl
/-- The checked single-shot handler example really runs to the recorded output. -/
theorem ask : run 500 Γ0 (load askBody) = output_ask := rfl
/-- The checked multishot handler example really runs to the recorded output. -/
theorem multishot : run 500 Γ0 (load multishotBody) = output_multishot := rfl
/-- The checked aborting handler example really runs to the recorded output. -/
theorem abort : run 500 Γ0 (load abortBody) = output_abort := rfl


namespace Observations

private def bad := Comp.prim .div (.int 7) (.int 0)
private def good := Comp.prim .add (.int 40) (.int 2)
private def spin := Comp.call "spin" []
private def world : Core := ⟨[⟨"spin", [], spin⟩]⟩
private def fixed : String → Option Bool := fun name => if name == "flag" then some true else none
private def choose (arm : Comp) := Comp.ite (.var "flag") arm spin
private def start (arm : Comp) : Conf := (.eval (choose arm) [("flag", .bool true)], [])

private theorem valid : HeadRewrite.Agrees fixed [("flag", .bool true)] := by
  intro name b h
  simp [fixed] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private def delay : Nat → Comp
  | 0 => .ret .unit
  | n + 1 => .ite (.bool true) (delay n) spin

/-- Every finite timeout is consistent with returning on the very next step. -/
theorem late_return (n : Nat) :
    observeWithin n world (load (delay n)) = none ∧
    observeWithin (n + 1) world (load (delay n)) = some (.returned .unit) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih

/-- One step is too little for the source, but enough for its folded residual. -/
theorem budgets :
    observeWithin 1 world (start good) = none ∧
    observeWithin 2 world (start good) = some (.returned (.int 42)) ∧
    observeWithin 1 world (.eval (HeadRewrite.specialize fixed (choose good))
      [("flag", .bool true)], []) = some (.returned (.int 42)) :=
  ⟨rfl, rfl, rfl⟩

/-- The selected division must still fault at its original operands. -/
theorem selected_fault :
    observes world (start bad) (.finite (.fault (.eval bad [("flag", .bool true)], []))) := by
  unfold start
  rw [HeadRewrite.sound world valid [] (choose bad)]
  exact observeWithin_sound (n := 0) rfl

/-- The self-call returns to its starting configuration after every step. -/
theorem loop : observes world (load spin) .diverges :=
  diverges_of_self_step rfl

/-- A discarded branch can terminate even when the selected branch diverges. -/
theorem selected_loop :
    observes world (load (.ite (.bool true) spin good)) .diverges := by
  have path : Runs world (load (.ite (.bool true) spin good)) (load spin) := Runs.one rfl
  rw [path.observations]
  exact loop

/-- A rewrite from a stuck computation to a loop cannot pass by having
no successful executions on either side. -/
theorem fault_ne_loop : observes world (load bad) ≠ observes world (load spin) := by
  intro h
  have badStops : observes world (load bad) (.finite (.fault (load bad))) :=
    observeWithin_sound (n := 0) rfl
  rw [h] at badStops
  cases observation_unique badStops loop

/-- Attempting to call a number gets stuck with a value on the stack. -/
theorem pending_argument :
    observeWithin 2 Γ0 (load (.app (.ret (.int 1)) [])) =
      some (.fault (.ret (.int 1), [.args [] []])) := rfl

end Observations

end Prism.Cert
