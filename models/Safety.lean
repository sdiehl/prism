import Meta

/- Type safety for the substitution semantics in Prism.lean.

A value type is a predicate on Core values. A computation either returns a
value of a given type or accepts an argument list. We type an open body at
every well-typed closing substitution. This makes the binding rules use the
same substitution, shadowing and parameter order as Step, without assuming
that the program terminates. Recursive calls use a separate signature table.

The pure model has no reduction for effects, I/O, errors or float operations.
None has a typing rule here. Integer division and remainder require a nonzero
divisor. These judgments are independent of the compiler's Core verifier.
-/
namespace Prism.Safety

abbrev ValueType := Value → Prop

inductive ResultType where
  | returns (A : ValueType)
  | arrow (params : List ValueType) (result : ResultType)

abbrev Signatures := String → Option (List ValueType × ResultType)

inductive Args : List ValueType → List Value → Prop where
  | nil : Args [] []
  | cons {A : ValueType} {As v vs} : A v → Args As vs → Args (A :: As) (v :: vs)

def integer : ValueType := fun v => ∃ i, v = .int i
def boolean : ValueType := fun v => ∃ b, v = .bool b
def unit : ValueType := fun v => v = .unit

inductive Binary : BinOp → Value → Value → ValueType → Prop where
  | arith {op a b} : op ∈ [BinOp.add, .sub, .mul] →
      Binary op (.int a) (.int b) integer
  | division {op a b} : op ∈ [BinOp.div, .rem] → b ≠ 0 →
      Binary op (.int a) (.int b) integer
  | compare {op a b} : op ∈ [BinOp.eq, .ne, .lt, .le, .gt, .ge] →
      Binary op (.int a) (.int b) boolean
  | logic {op a b} : op ∈ [BinOp.and, .or] → Binary op (.bool a) (.bool b) boolean

theorem Binary.result {op a b A} (h : Binary op a b A) :
    ∃ v, delta op a b = some v ∧ A v := by
  cases h with
  | arith ops =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ops
    rcases ops with rfl | rfl | rfl <;> exact ⟨_, rfl, _, rfl⟩
  | compare ops =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ops
    rcases ops with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, _, rfl⟩
  | logic ops =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ops
    rcases ops with rfl | rfl <;> exact ⟨_, rfl, _, rfl⟩
  | division ops nz =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ops
    rcases ops with rfl | rfl <;> simp [delta, integer]

/-- Every earlier pattern must be decidable. In particular, a record pattern
cannot be skipped on the way to an otherwise exhaustive wildcard. -/
inductive Covered (v : Value) : List (Pat × Comp) → Prop where
  | hit {p : Pat} {b rest env} : p.decided = true → matchPat p v = some env →
      Covered v ((p, b) :: rest)
  | next {p : Pat} {b rest} : p.decided = true → Covered v rest → Covered v ((p, b) :: rest)

theorem Covered.select {v arms} (h : Covered v arms) {P : Comp → Prop}
    (branches : ∀ p b, (p, b) ∈ arms → ∀ env, matchPat p v = some env → P (substMany env b)) :
    ∃ c, matchArms v arms = some c ∧ P c := by
  induction h with
  | hit d m =>
    exact ⟨_, by simp [matchArms, d, m], branches _ _ (.head _) _ m⟩
  | @next p b rest d _ ih =>
    cases m : matchPat p v with
    | some env => exact ⟨_, by simp [matchArms, d, m], branches _ _ (.head _) _ m⟩
    | none =>
      obtain ⟨c, eq, ok⟩ := ih (fun p' b' mem => branches p' b' (.tail _ mem))
      exact ⟨c, by simp [matchArms, d, m, eq], ok⟩

inductive Typed (sigs : Signatures) : Comp → ResultType → Prop where
  | ret {v} {A : ValueType} : A v → Typed sigs (.ret v) (.returns A)
  | bind {m x n A T} : Typed sigs m (.returns A) →
      (∀ v, A v → Typed sigs (substC x v n) T) → Typed sigs (.bind m x n) T
  | force {c T} : Typed sigs c T → Typed sigs (.force (.thunk c)) T
  | lam {xs body As T} : List.length xs = List.length As →
      (∀ vs, Args As vs → Typed sigs (substMany (bindParams xs vs) body) T) →
      Typed sigs (.lam xs body) (.arrow As T)
  | app {f vs As T} : Typed sigs f (.arrow As T) → Args As vs → Typed sigs (.app f vs) T
  | ite {v t e T} : boolean v → Typed sigs t T → Typed sigs e T → Typed sigs (.ite v t e) T
  | prim {op a b A} : Binary op a b A → Typed sigs (.prim op a b) (.returns A)
  | neg {lane i} : lane ≠ NegLane.float → Typed sigs (.neg lane (.int i)) (.returns integer)
  | call {name vs As T} : sigs name = some (As, T) → Args As vs → Typed sigs (.call name vs) T
  | cases {v arms T} {A : ValueType} : A v → (∀ w, A w → Covered w arms) →
      (∀ w, A w → ∀ p b, (p, b) ∈ arms → ∀ env, matchPat p w = some env →
        Typed sigs (substMany env b) T) → Typed sigs (.case v arms) T
  | dup {v} {A : ValueType} : A v → Typed sigs (.dup v) (.returns unit)
  | drop {v} {A : ValueType} : A v → Typed sigs (.drop v) (.returns unit)
  | withReuse {tok v body T} {A : ValueType} : A v → Typed sigs (substC tok .unit body) T →
      Typed sigs (.withReuse tok v body) T
  | reuse {tok v} {A : ValueType} : A v → Typed sigs (.reuse tok v) (.returns A)

/-- A thunk carries the type of its suspended computation. -/
def suspended (sigs : Signatures) (T : ResultType) : ValueType :=
  fun v => ∃ c, v = .thunk c ∧ Typed sigs c T

/-- Each declared function must exist and its body must check at its signature,
using the same signatures for recursive calls. -/
def Linked (Γ : Core) (sigs : Signatures) : Prop :=
  ∀ name As T, sigs name = some (As, T) → ∃ f, lookupFn Γ name = some f ∧
    f.params.length = As.length ∧
    ∀ vs, Args As vs → Typed sigs (substMany (bindParams f.params vs) f.body) T

variable {Γ : Core} {sigs : Signatures} {c d : Comp} {T : ResultType}

/-- A well-typed computation is terminal or takes a step of the same type. -/
theorem progress (link : Linked Γ sigs) (typed : Typed sigs c T) :
    Terminal c ∨ ∃ d, Step Γ c d ∧ Typed sigs d T := by
  induction typed with
  | ret | lam => exact .inl trivial
  | bind head body ih _ =>
    rcases ih with term | ⟨_, step, next⟩
    · rcases terminalCases term with ⟨v, rfl⟩ | ⟨_, _, rfl⟩
      · cases head with
        | ret hv => exact .inr ⟨_, .bindRet, body v hv⟩
      · cases head
    · exact .inr ⟨_, .bindCong step, .bind next body⟩
  | force body _ => exact .inr ⟨_, .forceThunk, body⟩
  | app fn args ih =>
    rcases ih with term | ⟨_, step, next⟩
    · rcases terminalCases term with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · cases fn
      · cases fn with
        | lam _ body => exact .inr ⟨_, .beta, body _ args⟩
    · exact .inr ⟨_, .appCong step, .app next args⟩
  | ite cond yes no _ _ =>
    obtain ⟨b, rfl⟩ := cond
    cases b
    · exact .inr ⟨_, .ifFalse, no⟩
    · exact .inr ⟨_, .ifTrue, yes⟩
  | prim op =>
    obtain ⟨_, eq, hv⟩ := op.result
    exact .inr ⟨_, .prim eq, .ret hv⟩
  | @neg lane i valid =>
    cases lane with
    | int | i64 => exact .inr ⟨_, .neg rfl, .ret ⟨-i, rfl⟩⟩
    | float => exact absurd rfl valid
  | call sig args =>
    obtain ⟨_, found, _, body⟩ := link _ _ _ sig
    exact .inr ⟨_, .call found, body _ args⟩
  | @cases v arms R A hv covered branches _ =>
    obtain ⟨_, eq, body⟩ := (covered _ hv).select (P := fun b => Typed sigs b R) (branches _ hv)
    exact .inr ⟨_, .caseMatch eq, body⟩
  | dup => exact .inr ⟨_, .dupStep, .ret rfl⟩
  | drop => exact .inr ⟨_, .dropStep, .ret rfl⟩
  | withReuse _ body _ => exact .inr ⟨_, .withReuseStep, body⟩
  | reuse hv => exact .inr ⟨_, .reuseStep, .ret hv⟩

/-- Determinism makes the typed successor the only possible successor. -/
theorem preservation (link : Linked Γ sigs) (typed : Typed sigs c T)
    (step : Step Γ c d) : Typed sigs d T := by
  rcases progress link typed with term | ⟨_, next, ok⟩
  · exact absurd step (terminalNoStep term)
  · exact next.deterministic step ▸ ok

/-- Every finite prefix preserves the original type and excludes all of
    Meta's stuck configurations, even for a diverging program. -/
theorem typeSafety (link : Linked Γ sigs) (typed : Typed sigs c T)
    (run : Steps Γ c d) : Typed sigs d T ∧ ¬Stuck Γ d := by
  induction run with
  | refl =>
    refine ⟨typed, fun bad => ?_⟩
    rcases progress link typed with term | ⟨_, step, _⟩
    · exact stuckNotTerminal bad term
    · exact stuckNoStep bad step
  | head step _ ih => exact ih (preservation link typed step)

/-- A returned answer satisfies the declared value type. -/
theorem resultType {A : ValueType} {v : Value} (link : Linked Γ sigs)
    (typed : Typed sigs c (.returns A)) (run : Steps Γ c (.ret v)) : A v := by
  cases (typeSafety link typed run).1 with
  | ret hv => exact hv

end Prism.Safety
