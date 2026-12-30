import CEK

/-! Maximal CEK runs. A finite budget can confirm a halt. Only a proof
about every prefix can establish divergence. -/

namespace Prism

/-- Preserve the exact stuck configuration, including pending frames.
The CEK has no separate transition for a runtime diagnostic. -/
inductive Halt where
  | returned (value : Rv)
  | fault (stuck : Conf)

/-- Classify a configuration after checking that it cannot step. -/
private def classify : Conf → Halt
  | (.ret v, []) => .returned v
  | c => .fault c

/-- The executable observation used by the oracle. None means the budget
ended while a transition was still possible, even for a budget of zero. -/
def observeWithin (fuel : Nat) (Γ : Core) (start : Conf) : Option Halt :=
  let final := run fuel Γ start

  match step Γ final with
    | none => some (classify final)
    | some _ => none

/-- A finite run to a configuration with no successor. -/
def Stops (Γ : Core) (start final : Conf) : Prop := Runs Γ start final ∧ step Γ final = none

/-- Every finite prefix has an actual successor. -/
def Diverges (Γ : Core) (start : Conf) : Prop := ∀ n, ∃ next, step Γ (run n Γ start) = some next

/-- An unbounded observation has no timeout constructor. -/
inductive Outcome where
  | finite (result : Halt)
  | diverges

/-- The behavior of one configuration, independent of evaluation budget. -/
def observes (Γ : Core) (start : Conf) : Outcome → Prop
  | .finite result => ∃ final, Stops Γ start final ∧ classify final = result
  | .diverges => Diverges Γ start

variable {Γ : Core} {a b c : Conf}

/-- The executable runner always follows a finite prefix of the semantics. -/
theorem run_reachable (fuel : Nat) (Γ : Core) (start : Conf) : Runs Γ start (run fuel Γ start) := by
  induction fuel generalizing start with
    | zero => exact .refl
    | succ n ih =>
      rw [run]
      split
      · next hs => exact .step hs (ih _)
      · exact .refl

/-- Every finite derivation is realized by some budget. -/
theorem Runs.atFuel (h : Runs Γ a b) : ∃ n, run n Γ a = b := by
  induction h with
    | refl => exact ⟨0, rfl⟩
    | step hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [run, hs]; exact hn⟩

/-- A bounded result is sound for arbitrary stacks, including faults. -/
theorem observeWithin_sound
    {n : Nat}
    {r : Halt}
    (h : observeWithin n Γ a = some r) : observes Γ a (.finite r) := by
  dsimp only [observeWithin] at h
  split at h
  · next hs => exact ⟨_, ⟨run_reachable n Γ a, hs⟩, Option.some.inj h⟩
  · contradiction

/-- Every finite observation is detected at a sufficiently large budget. -/
theorem observeWithin_complete
    {r : Halt}
    (h : observes Γ a (.finite r)) : ∃ n, observeWithin n Γ a = some r := by
  obtain ⟨final, ⟨path, stop⟩, rfl⟩ := h
  obtain ⟨n, hn⟩ := path.atFuel
  exact ⟨n, by simp [observeWithin, hn, stop]⟩

/-- A timeout is a property of a single prefix. Divergence quantifies over all of them. -/
theorem diverges_iff_all_timeouts : Diverges Γ a ↔ ∀ n, observeWithin n Γ a = none := by
  constructor
  · intro h n
    obtain ⟨next, hs⟩ := h n
    simp [observeWithin, hs]
  · intro h n
    cases hs : step Γ (run n Γ a) with
      | some x => exact ⟨x, rfl⟩
      | none =>
        have := h n
        simp [observeWithin, hs] at this

/-- The CEK is deterministic. A finite maximal run excludes an infinite one. -/
theorem diverges_iff_no_stop : Diverges Γ a ↔ ¬∃ final, Stops Γ a final := by
  constructor
  · rintro h ⟨final, path, stop⟩
    obtain ⟨n, hn⟩ := path.atFuel
    obtain ⟨next, hs⟩ := h n
    rw [hn, stop] at hs
    contradiction
  · intro h n
    cases hs : step Γ (run n Γ a) with
      | some x => exact ⟨x, rfl⟩
      | none => exact False.elim (h ⟨_, run_reachable n Γ a, hs⟩)

private theorem step_after_run (n : Nat) (hs : step Γ (run n Γ a) = some b) : run (n + 1) Γ a = b := by
  induction n generalizing a with
    | zero =>
      simp only [run] at hs
      simp [run, hs]
    | succ n ih =>
      cases hstep : step Γ a with
        | none => simp [run, hstep] at hs
        | some next =>
          simp only [run, hstep] at hs ⊢
          exact ih hs

/-- Divergence is exactly an infinite sequence of genuine transitions.
The runner's repeated copies of a halted state cannot witness it. -/
theorem diverges_iff_infinite :
    Diverges Γ a ↔ ∃ path : Nat → Conf, path 0 = a ∧ ∀ n, MStep Γ (path n) (path (n + 1)) := by
  constructor
  · intro h
    refine ⟨fun n => run n Γ a, rfl, ?_⟩
    intro n
    obtain ⟨next, hs⟩ := h n
    exact hs.trans (congrArg some (step_after_run n hs).symm)
  · rintro ⟨path, initial, steps⟩ n
    have prefix_eq : run n Γ a = path n := by
      induction n with
        | zero => exact initial.symm
        | succ k ih => exact step_after_run k (by rw [ih]; exact steps k)
    exact ⟨path (n + 1), by rw [prefix_eq]; exact steps n⟩

/-- Classification is total as a proposition. This supplies no decision
procedure for termination. -/
theorem observation_exists (Γ : Core) (a : Conf) : ∃ o, observes Γ a o := by
  by_cases h : ∃ final, Stops Γ a final
  · obtain ⟨final, hs⟩ := h
    exact ⟨.finite (classify final), final, hs, rfl⟩
  · exact ⟨.diverges, diverges_iff_no_stop.mpr h⟩

private theorem finite_unique
    {r : Halt}
    (h : observes Γ a (.finite r))
    {o : Outcome}
    (ho : observes Γ a o) : Outcome.finite r = o := by
  obtain ⟨final, hs, rfl⟩ := h
  cases o with
    | diverges => exact False.elim (diverges_iff_no_stop.mp ho ⟨_, hs⟩)
    | finite other =>
      obtain ⟨last, ht, rfl⟩ := ho
      rw [runs_to_halt_unique hs.1 hs.2 ht.1 ht.2]

/-- A start cannot have two different outcomes, even at different budgets. -/
theorem observation_unique {x y : Outcome} (hx : observes Γ a x) (hy : observes Γ a y) : x = y := by
  cases x with
    | finite _ => exact finite_unique hx hy
    | diverges =>
      cases y with
        | finite _ => exact (finite_unique hy hx).symm
        | diverges => rfl

/-- A certified finite prefix can be dropped without losing any observation. -/
theorem Runs.observations (path : Runs Γ a b) : observes Γ a = observes Γ b := by
  have stops : ∀ last, Stops Γ a last ↔ Stops Γ b last := by
    intro last
    induction path with
      | refl => exact Iff.rfl
      | step hs _ ih =>
        rw [← ih]
        constructor
        · rintro ⟨runTo, terminal⟩
          cases runTo with
            | refl =>
              rw [terminal] at hs
              contradiction
            | step ht rest =>
              cases Option.some.inj (ht.symm.trans hs)
              exact ⟨rest, terminal⟩
        · exact fun h => ⟨.step hs h.1, h.2⟩
  funext outcome
  apply propext
  cases outcome <;> simp only [observes, diverges_iff_no_stop, stops]

/-- Two programs may take different numbers of steps to reach a common
configuration. Their entire maximal outcomes still agree. -/
theorem observations_of_join
    (left : Runs Γ a c)
    (right : Runs Γ b c) : observes Γ a = observes Γ b :=
  left.observations.trans right.observations.symm

/-- The machine observation extends the existing successful big-step judgment. -/
theorem BEval.observes_return
    {program : Comp}
    {v : Rv}
    (h : BEval Γ [] program v) : observes Γ (load program) (.finite (.returned v)) :=
  ⟨_, ⟨load_runs h, rfl⟩, rfl⟩

/-- Once a result is observed, further fuel cannot change it. -/
theorem observeWithin_stable
    {n : Nat}
    {r : Halt}
    (h : observeWithin n Γ a = some r)
    (extra : Nat) : observeWithin (n + extra) Γ a = some r := by
  induction n generalizing a with
    | zero =>
      cases hs : step Γ a with
        | some next => simp [observeWithin, run, hs] at h
        | none =>
          cases extra with
            | zero => exact h
            | succ k => simpa [observeWithin, run, hs] using h
    | succ n ih =>
      rw [Nat.succ_add]
      cases hs : step Γ a with
        | none => simpa [observeWithin, run, hs] using h
        | some next =>
          simp only [observeWithin, run, hs] at h ⊢
          exact ih h

/-- A repeated state is a finite witness of divergence for this deterministic machine. -/
theorem diverges_of_self_step (h : step Γ a = some a) : Diverges Γ a := by
  intro n
  have fixed : run n Γ a = a := by
    induction n with
      | zero => rfl
      | succ n ih => simp [run, h, ih]
  exact ⟨a, by rw [fixed, h]⟩

namespace HeadRewrite

/-- Static booleans must describe the actual environment, including shadowing. -/
def Agrees (facts : String → Option Bool) (env : Env) : Prop :=
  ∀ name b, facts name = some b → envLookup env name = some (.bool b)

private def known (facts : String → Option Bool) : Value → Option Bool
  | .bool b => some b
  | .var x => facts x
  | _ => none

private theorem known_sound
    {facts : String → Option Bool}
    {env : Env}
    (valid : Agrees facts env)
    {v : Value}
    {b : Bool}
    (h : known facts v = some b) : atomEval env v = some (.bool b) := by
  cases v <;> simp [known] at h
  · exact valid _ _ h
  · subst b
    rfl

private def foldInts (op : BinOp) (x y : Int) : Comp :=
  match deltaR op (.int x) (.int y) with
    | some (.int n) => .ret (.int n)
    | some (.bool b) => .ret (.bool b)
    | _ => .prim op (.int x) (.int y)

/-- Model the local rules for selecting known branches and folding literals.
Stop at the first dynamic computation. Never visit a discarded branch. -/
def specialize (facts : String → Option Bool) : Comp → Comp
  | .ite v yes no =>
    match known facts v with
      | some true => specialize facts yes
      | some false => specialize facts no
      | none => .ite v yes no
  | .prim op (.int x) (.int y) => foldInts op x y
  | other => other

private theorem fold_sound
    (Γ : Core)
    (env : Env)
    (stk : Stack)
    (op : BinOp)
    (x y : Int) :
    observes Γ (.eval (.prim op (.int x) (.int y)) env, stk) =
      observes Γ (.eval (foldInts op x y) env, stk) := by
  unfold foldInts
  split
  · next n h =>
      exact observations_of_join (c := (.ret (.int n), stk))
              (Runs.one (by simp [step, atomEval, h]))
              (Runs.one rfl)
  · next b h =>
      exact observations_of_join (c := (.ret (.bool b), stk))
              (Runs.one (by simp [step, atomEval, h]))
              (Runs.one rfl)
  · rfl

/-- Any admissible dynamic environment and continuation see the same outcome.
The two programs may require different fuel budgets. -/
theorem sound
    (Γ : Core)
    {facts : String → Option Bool}
    {env : Env}
    (valid : Agrees facts env)
    (stk : Stack)
    (program : Comp) :
    observes Γ (.eval program env, stk) = observes Γ (.eval (specialize facts program) env, stk) := by
  induction program using specialize.induct facts with
    | case1 v yes no h ih =>
      rw [specialize, h]
      exact (Runs.one (by simp [step, known_sound valid h])).observations.trans ih
    | case2 v yes no h ih =>
      rw [specialize, h]
      exact (Runs.one (by simp [step, known_sound valid h])).observations.trans ih
    | case3 v yes no h => rw [specialize, h]
    | case4 op x y => exact fold_sound Γ env stk op x y
    | case5 => rw [specialize] <;> assumption

end HeadRewrite

end Prism
