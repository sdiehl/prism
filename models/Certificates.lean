import Regions
import Safety
import Observations
import TraceReplay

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

namespace RegionChecks

open Regions

-- Address 0 lives in an outer region. A heap closure at 1 captures
-- address 2 in the closing region. Its own allocation domain tells us
-- nothing about the safety of the captured address.
private def heap : Heap where
  owner x := if x = 0 then some 7 else if x = 2 then some 8 else none
  edge x y := x = 1 ∧ y = 2

private def entry : Regions.Env Addr := fun _ => 0

example : Safe heap 8 0 := by
  have frame : Regions.Frame heap 8 (fun x => x = 0) := by
    constructor
    · intro x hx
      subst x
      decide
    · intro x y hx edge
      exact absurd (hx.symm.trans edge.1) (by decide)
  have run : Eval heap entry (.bind 1 (.var 0) (.var 1)) 0 :=
    .bind .var .var
  intro z path
  exact clean_exit frame (ρ := entry) (fun _ => rfl)
    (.outsideResult run rfl) (.inr rfl) path

example : ¬ Safe heap 7 0 := fun safe => safe .here rfl

private def escape : Regions.Expr := .bind 1 .product (.closure [1])

example : Eval heap entry escape 1 := by
  apply Eval.bind (x := 2) .product
  apply Eval.closure rfl
  intro y edge
  exact ⟨1, by decide, edge.2.symm⟩

example : ¬ Safe heap 8 1 :=
  fun safe => safe (.via (y := 2) ⟨rfl, rfl⟩ .here) rfl

example : outside (fun _ => true) escape = false := rfl
example : outside (fun _ => true) (.choice (.var 0) escape) = false := rfl
example : outside (fun _ => true) (.field .unknown) = false := rfl
example : outside (fun _ => true) (.bind 1 .product (.closure [0])) = true := rfl

end RegionChecks

namespace TypeSafety

open Safety

private def signatures : Signatures := fun name =>
  if name = "fact" then some ([integer], .returns integer) else none

private theorem linked : Linked factΓ signatures := by
  intro name As T sig
  unfold signatures at sig
  split at sig
  · subst name
    cases sig
    unfold factΓ
    refine ⟨_, rfl, rfl, ?_⟩
    intro vs args
    cases args with
    | cons value rest =>
      cases rest
      obtain ⟨n, rfl⟩ := value
      refine .bind (A := boolean) (.prim (.compare (by simp))) ?_
      rintro _ ⟨b, rfl⟩
      refine .ite ⟨b, rfl⟩ (.ret ⟨1, rfl⟩) ?_
      refine .bind (A := integer) (.prim (.arith (by simp))) ?_
      rintro _ ⟨m, rfl⟩
      refine .bind (A := integer) (.call (As := [integer]) rfl (.cons ⟨m, rfl⟩ .nil)) ?_
      rintro _ ⟨r, rfl⟩
      exact .prim (.arith (by simp))
  · contradiction

/-- The recursive fixture is safe at every input and every step count. -/
theorem factorial (n : Int) {c : Comp} (run : Steps factΓ (.call "fact" [.int n]) c) :
    Typed signatures c (.returns integer) ∧ ¬Stuck factΓ c :=
  typeSafety linked (.call (As := [integer]) rfl (.cons ⟨n, rfl⟩ .nil)) run

/-- A suspended function can cross a bind and still be applied at its type. -/
theorem suspendedIdentity (n : Int) :
    Typed signatures
      (.bind (.ret (.thunk (.lam ["x"] (.ret (.var "x"))))) "k"
        (.app (.force (.var "k")) [.int n])) (.returns integer) := by
  refine .bind (A := suspended signatures (.arrow [integer] (.returns integer))) ?_ ?_
  · refine .ret ⟨_, rfl, .lam rfl ?_⟩
    intro vs args
    cases args with
    | cons value rest =>
      cases rest
      obtain ⟨m, rfl⟩ := value
      exact .ret ⟨m, rfl⟩
  · rintro _ ⟨body, rfl, ok⟩
    exact .app (.force ok) (.cons ⟨n, rfl⟩ .nil)

/-- The untyped progress theorem allows these stuck terms. No result type
can make them pass the typed judgment. -/
theorem badAdd (T : ResultType) :
    ¬Typed signatures (.prim .add (.bool true) (.int 1)) T :=
  fun h => (typeSafety linked h .refl).2 (.primStuck _ _ _ rfl)

theorem zeroDivisor (n : Int) (T : ResultType) :
    ¬Typed signatures (.prim .div (.int n) (.int 0)) T :=
  fun h => (typeSafety linked h .refl).2 (.primStuck _ _ _ rfl)

theorem missingArm (T : ResultType) :
    ¬Typed signatures (.case (.bool false) [(.bool true, .ret .unit)]) T :=
  fun h => (typeSafety linked h .refl).2 (.caseNoMatch _ _ rfl)

end TypeSafety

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

namespace RepeatedReads

open TraceReplay

private def twice : Comp :=
  .bind .readInt "x" (.bind (.print (.var "x")) "_"
    (.bind .readInt "y" (.print (.var "y"))))

private def echo (y : Int) : List TraceReplay.Observation :=
  [.reply () 7, .output (.print (.int 7)), .reply () y, .output (.print (.int y))]

private def play := TraceReplay.check (cek Γ0) 16 (load twice)

/-- The two reads have identical answers and separate output events. -/
theorem parent : play (echo 7) = some (echo 7, (.ret .unit, [])) := rfl

/-- Changing the second answer preserves the first print. -/
theorem edit_second : play (echo 9) = some (echo 9, (.ret .unit, [])) := rfl

/-- Reusing the parent’s last print after the edit fails replay. -/
theorem stale_output :
    play ((echo 9).take 3 ++ [.output (.print (.int 7))]) = none := rfl

/-- A prefix ending at the second read is incomplete. -/
theorem truncated : play ((echo 7).take 2) = none := rfl

/-- Even an identical unused reply invalidates a complete tape. -/
theorem trailing : play (echo 7 ++ [.reply () 7]) = none := rfl

/-- A valid tape cannot compensate for an exhausted step budget. -/
theorem exhausted : TraceReplay.check (cek Γ0) 2 (load twice) (echo 7) = none := rfl

private def clock : Machine Bool String Int Unit
  | false => .ask "time" fun _ => true
  | true => .halt

/-- The same answer to a different request cannot satisfy the clock read. -/
theorem wrong_request : TraceReplay.check clock 3 false [.reply "random" 7] = none := rfl

end RepeatedReads

end Prism.Cert
