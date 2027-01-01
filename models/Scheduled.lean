/- The result positions visited by Lower.Reduce.scheduled. State includes
   bindings and the observable trace. A strict prefix either supplies the
   state for the suffix or exits with an opaque outcome. Branch selection
   supplies both the selected index and its field bindings.

   At this boundary a transfer is silent and preserves the driver stack.
   Calls, prompts, cleanup, nested frames and lambda bodies are opaque.
   Equality is extensional, ignoring allocation, fuel and stack limits.
   This is a model of the local rule, not an extraction of the compiler. -/
namespace Scheduled

variable {S R : Type}

inductive Tail (S R : Type) where
  | leaf (run : S → R)
  | transfer (inner : Tail S R)
  | seq (first : S → R ⊕ S) (rest : Tail S R)
  | decide (test : S → Bool) (yes no : Tail S R)
  | branch {n : Nat} (select : S → R ⊕ (Fin n × S)) (arms : Fin n → Tail S R)

/-- Remove at most one transfer on any path. The predicate models the
    policy at an entry, callback or driver frame. Native stack bounds rely
    on the backend honoring equal-arity tail calls. -/
def scheduled (allow : Tail S R → Bool) : Tail S R → Tail S R
  | .leaf f => .leaf f
  | .transfer a => if allow a then a else .transfer a
  | .seq f b => .seq f (scheduled allow b)
  | .decide c a b => .decide c (scheduled allow a) (scheduled allow b)
  | .branch select arms => .branch select (fun i => scheduled allow (arms i))

/-- The earlier action rule only recognized a transfer at the root. -/
def prior : Tail S R → Tail S R
  | .transfer a => a
  | t => t

inductive Turn (S R : Type) where
  | stop (outcome : R)
  | bounce (state : S) (action : Tail S R)

/-- Execute to the first command boundary, without consuming any transfer. -/
def enter : Tail S R → S → Turn S R
  | .leaf f, s => .stop (f s)
  | .transfer a, s => .bounce s a
  | .seq f b, s =>
    match f s with
    | .inl r => .stop r
    | .inr s' => enter b s'
  | .decide c a b, s => if c s then enter a s else enter b s
  | .branch select arms, s =>
    match select s with
    | .inl r => .stop r
    | .inr (i, s') => enter (arms i) s'

/-- The transfer arm of Lower.Drive.driver_entry does not pop a frame. -/
inductive Step {K : Type} : (Turn S R × K) → (Turn S R × K) → Prop where
  | transfer (s a stack) : Step (.bounce s a, stack) (enter a s, stack)

/-- Even under an arbitrary saved stack the two runs meet immediately
    or after exactly one silent step on the original side. -/
theorem simulation (allow : Tail S R → Bool) {K : Type} (t : Tail S R) (s : S) (k : K) :
    enter t s = enter (scheduled allow t) s ∨ Step (enter t s, k) (enter (scheduled allow t) s, k) := by
  induction t generalizing s with
  | leaf => exact .inl rfl
  | transfer a =>
    cases h : allow a
    · left; simp [scheduled, h]
    · right; simpa [scheduled, h, enter] using (Step.transfer s a k)
  | seq f b ih =>
    cases h : f s with
    | inl => left; simp [scheduled, enter, h]
    | inr s' => simpa [scheduled, enter, h] using ih s'
  | decide c a b ha hb =>
    cases h : c s
    · simpa [scheduled, enter, h] using hb s
    · simpa [scheduled, enter, h] using ha s
  | branch select arms ih =>
    cases h : select s with
    | inl => left; simp [scheduled, enter, h]
    | inr pair =>
      obtain ⟨i, s'⟩ := pair
      simpa [scheduled, enter, h] using ih i s'

/-- Count transfer commands until the next opaque outcome. -/
inductive Runs : Turn S R → Nat → R → Prop where
  | stop (r) : Runs (.stop r) 0 r
  | bounce {s a n r} : Runs (enter a s) n r → Runs (.bounce s a) (n + 1) r

def observes (t : Tail S R) (s : S) (r : R) := ∃ n, Runs (enter t s) n r

private theorem step_runs {K : Type} {a b : Turn S R} {k : K} (h : Step (a, k) (b, k))
    (r : R) : (∃ n, Runs a n r) ↔ (∃ n, Runs b n r) := by
  cases h
  constructor
  · rintro ⟨_, run⟩
    cases run with
    | bounce next => exact ⟨_, next⟩
  · rintro ⟨_, run⟩
    exact ⟨_, .bounce run⟩

/-- The same outcome needs either the original number of transfers
    or one fewer. This bound concerns driver turns, not machine cost. -/
theorem cost (allow : Tail S R → Bool) {t : Tail S R} {s : S} {n : Nat} {r : R} (h : Runs (enter t s) n r) :
    Runs (enter (scheduled allow t) s) n r ∨
    ∃ m, n = m + 1 ∧ Runs (enter (scheduled allow t) s) m r := by
  rcases simulation allow t s () with same | step
  · exact .inl (same ▸ h)
  · right
    generalize enter t s = before at h step
    generalize enter (scheduled allow t) s = after at step ⊢
    cases step
    cases h with
    | bounce rest => exact ⟨_, rfl, rest⟩

theorem preservation (allow : Tail S R → Bool) (t : Tail S R) : observes (scheduled allow t) = observes t := by
  funext s r
  apply propext
  unfold observes
  rcases simulation allow t s () with h | h
  · rw [h]
  · exact (step_runs h r).symm

private def always (_ : Tail S R) := true

/-- The saved action used the old root-only rule. The continuation was
    previously untouched. Both are now scheduled on their own driver turn. -/
theorem withNext (action : Tail S R) (body : Tail S R) :
    (observes (scheduled always action), observes (scheduled always body)) =
    (observes (prior action), observes body) := by
  rw [preservation, preservation]
  cases action with
  | transfer t =>
    simpa [prior, scheduled, always] using
      congrArg (fun f => (f, observes body)) (preservation always (.transfer t)).symm
  | _ => rfl

/-- A suspended operation appends the saved arrow to the queue. Any client
    of the queue can supply different states on repeated resumptions. -/
theorem replay {A : Type} (q : List (S → R → Prop)) (body : Tail S R)
    (client : List (S → R → Prop) → A) :
    client (q ++ [observes (scheduled always body)]) = client (q ++ [observes body]) := by
  rw [preservation]

end Scheduled
