import Replay

/-! Finite runs of a deterministic machine. Only a reply can choose a
successor. Outputs are supplied by the machine, never by the replay tape.
All arguments of a request belong in Q, including any scheduling decision. -/

namespace Prism.TraceReplay

variable {S Q A O : Type}

inductive Event (Q A O : Type) where
  | reply (request : Q) (answer : A)
  | output (value : O)
  deriving DecidableEq

inductive Action (S Q A O : Type) where
  | halt
  | tick (out : Option O) (next : S)
  | ask (request : Q) (resume : A → S)

abbrev Machine (S Q A O : Type) := S → Action S Q A O

def replies : List (Event Q A O) → List A
  | [] => []
  | .reply _ a :: rest => a :: replies rest
  | .output _ :: rest => replies rest

/-- A finite recording. A path may stop before the next request. -/
inductive Path (δ : Machine S Q A O) : S → List (Event Q A O) → S → Prop where
  | refl (s) : Path δ s [] s
  | silent {s t u es} : δ s = .tick none t → Path δ t es u → Path δ s es u
  | emit {s t u es o} : δ s = .tick (some o) t → Path δ t es u →
      Path δ s (.output o :: es) u
  | read {s k u es q a} : δ s = .ask q k → Path δ (k a) es u →
      Path δ s (.reply q a :: es) u

variable {δ : Machine S Q A O} {s t : S} {es : List (Event Q A O)}

section Checker

variable [DecidableEq Q] [DecidableEq O]

/-- Replay refuses a short budget, missing input, extra events, or a
different request or output. It needs no equality test on machine states. -/
def check (δ : Machine S Q A O) :
    Nat → S → List (Event Q A O) → Option (List (Event Q A O) × S)
  | 0, _, _ => none
  | n + 1, state, tape =>
    match δ state, tape with
    | .halt, [] => some ([], state)
    | .tick none next, rest => check δ n next rest
    | .tick (some o) next, .output x :: rest =>
      if o = x then (check δ n next rest).map fun (ys, u) => (.output o :: ys, u)
      else none
    | .ask q k, .reply p a :: rest =>
      if q = p then (check δ n (k a) rest).map fun (ys, u) => (.reply q a :: ys, u)
      else none
    | _, _ => none

/-- Every complete recording plays back with exactly the recorded events
and final state, for every sufficiently large budget. -/
theorem faithful (run : Path δ s es t) (finished : δ t = .halt) :
    ∃ bound, ∀ n ≥ bound, check δ n s es = some (es, t) := by
  induction run with
  | refl =>
    refine ⟨1, ?_⟩
    rintro (_ | n) h
    · omega
    · simp [check, finished]
  | silent step _ ih | emit step _ ih | read step _ ih =>
    obtain ⟨bound, enough⟩ := ih finished
    refine ⟨bound + 1, ?_⟩
    rintro (_ | n) h
    · omega
    · simp [check, step, enough n (by omega)]

private theorem accepted {α β γ : Type} [DecidableEq α] {x y : α} {r : Option β}
    {f : β → γ} {z : γ} (ok : (if x = y then r.map f else none) = some z) :
    x = y ∧ ∃ v, r = some v ∧ f v = z := by
  split at ok
  · exact ⟨by assumption, Option.map_eq_some_iff.mp ok⟩
  · contradiction

private def ValidAt (δ : Machine S Q A O) (n : Nat) : Prop :=
  ∀ {s es seen t}, check δ n s es = some (seen, t) →
    Path δ s es t ∧ δ t = .halt ∧ seen = es

private theorem valid_succ {n : Nat} (ih : ValidAt δ n) : ValidAt δ (n + 1) := by
  intro state tape seen final ok
  unfold check at ok
  split at ok
  · cases ok
    exact ⟨.refl _, by assumption, rfl⟩
  · obtain ⟨path, finished, eq⟩ := ih ok
    exact ⟨.silent (by assumption) path, finished, eq⟩
  · obtain ⟨rfl, ⟨ys, u⟩, replayed, eq⟩ := accepted ok
    cases eq
    obtain ⟨path, finished, rfl⟩ := ih replayed
    exact ⟨.emit (by assumption) path, finished, rfl⟩
  · obtain ⟨rfl, ⟨ys, u⟩, replayed, eq⟩ := accepted ok
    cases eq
    obtain ⟨path, finished, rfl⟩ := ih replayed
    exact ⟨.read (by assumption) path, finished, rfl⟩
  · contradiction
/-- Success certifies a complete run. This also rules out accepting a
proper prefix of a valid run at a fuel cutoff. -/
theorem sound {fuel : Nat} {seen : List (Event Q A O)}
    (ok : check δ fuel s es = some (seen, t)) :
    Path δ s es t ∧ δ t = .halt ∧ seen = es := by
  revert ok
  have valid : ValidAt δ fuel := by
    induction fuel with
    | zero => simp [ValidAt, check]
    | succ _ ih => exact valid_succ ih
  exact valid

end Checker

/-- Both runs consume the same answers up to a specified position. No
agreement on subsequent control flow, replies or termination is assumed. -/
def Fork (δ : Machine S Q A O) (s : S) (shared : List A) (a b : A)
    (left right : List (Event Q A O)) : Prop :=
  ∃ pre cut q k xs ys, Path δ s pre cut ∧ δ cut = .ask q k ∧ replies pre = shared ∧
    left = pre ++ .reply q a :: xs ∧ right = pre ++ .reply q b :: ys

/-- Invert a nonempty recording using only the current state. -/
private theorem Path.next (path : Path δ s es t) (nonempty : replies es ≠ []) :
    match δ s with
    | .halt => False
    | .tick none u => Path δ u es t
    | .tick (some o) u => ∃ rest, es = .output o :: rest ∧ Path δ u rest t
    | .ask q k => ∃ a rest, es = .reply q a :: rest ∧ Path δ (k a) rest t := by
  cases path with
  | refl => exact absurd rfl nonempty
  | silent step tail =>
    rw [step]
    exact tail
  | emit step tail =>
    rw [step]
    exact ⟨_, rfl, tail⟩
  | read step tail =>
    rw [step]
    exact ⟨_, _, rfl, tail⟩

/-- Changing an answer cannot affect the state or request that produced it. -/
theorem branch {u : S} {fs : List (Event Q A O)} {shared xs ys : List A} {a b : A}
    (parent : Path δ s es t) (child : Path δ s fs u)
    (left : replies es = shared ++ a :: xs) (right : replies fs = shared ++ b :: ys) :
    Fork δ s shared a b es fs := by
  induction parent generalizing shared fs with
  | refl => simp [replies] at left
  | silent step _ ih =>
    have tail := child.next (by simp [right])
    rw [step] at tail
    obtain ⟨pre, cut, q, k, l, r, path, atCut, eq, h₁, h₂⟩ := ih tail left right
    exact ⟨pre, cut, q, k, l, r, .silent step path, atCut, eq, h₁, h₂⟩
  | emit step _ ih =>
    have next := child.next (by simp [right])
    rw [step] at next
    obtain ⟨_, rfl, tail⟩ := next
    obtain ⟨pre, cut, q, k, l, r, path, atCut, eq, h₁, h₂⟩ := ih tail left right
    exact ⟨_ :: pre, cut, q, k, l, r, .emit step path, atCut, eq,
      congrArg _ h₁, congrArg _ h₂⟩
  | read step _ ih =>
    have next := child.next (by simp [right])
    rw [step] at next
    obtain ⟨_, _, rfl, tail⟩ := next
    cases shared with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj left
      obtain ⟨rfl, _⟩ := List.cons.inj right
      exact ⟨[], _, _, _, _, _, .refl _, step, rfl, rfl, rfl⟩
    | cons v vs =>
      obtain ⟨rfl, hl⟩ := List.cons.inj left
      obtain ⟨rfl, hr⟩ := List.cons.inj right
      obtain ⟨pre, cut, q, k, l, r, path, atCut, eq, h₁, h₂⟩ := ih tail hl hr
      exact ⟨_ :: pre, cut, q, k, l, r, .read step path, atCut,
        congrArg _ eq, congrArg _ h₁, congrArg _ h₂⟩

/-- A genuine edit has an exact first differing event, even when the same
request occurs repeatedly. Event positions count outputs as well as reads. -/
theorem Fork.first {fs : List (Event Q A O)} {shared : List A} {a b : A}
    (fork : Fork δ s shared a b es fs) (changed : a ≠ b) :
    ∃ i, es.take i = fs.take i ∧ replies (es.take i) = shared ∧ es[i]? ≠ fs[i]? := by
  obtain ⟨pre, _, _, _, _, _, _, _, eq, rfl, rfl⟩ := fork
  exact ⟨pre.length, by simp [eq, changed]⟩

/-! The CEK adapter adds observations to the existing traced machine.
The three print forms differ even when they receive the same operand.
The model observes scalar values before formatting. -/

inductive Scalar where
  | int (value : Int)
  | floatBits (bits : UInt64)
  | text (value : String)
  | bool (value : Bool)
  | unit
  | opaqueValue
  deriving DecidableEq

inductive Output where
  | print (v : Scalar)
  | printf (v : Scalar)
  | prints (v : Scalar)
  deriving DecidableEq

private def scalar (env : Env) (v : Value) : Scalar :=
  match atomEval env v with
  | some (.int n) => .int n
  | some (.float f) => .floatBits f.toBits
  | some (.bool b) => .bool b
  | some (.str x) => .text x
  | some .unit => .unit
  | _ => .opaqueValue

private def outputAt : Conf → Option Output
  | (.eval (.print v) env, _) => some (.print (scalar env v))
  | (.eval (.printf v) env, _) => some (.printf (scalar env v))
  | (.eval (.prints v) env, _) => some (.prints (scalar env v))
  | _ => none

abbrev Observation := Event Unit Int Output

/-- The sole input operation of Replay.lean is readInt. The read carries
its actual stack into the continuation, including any installed handlers. -/
def cek (Γ : Core) : Machine Conf Unit Int Output
  | (.eval .readInt _, stk) => .ask () fun a => (.ret (.int a), stk)
  | c =>
    match step Γ c with
    | none => .halt
    | some next => .tick (outputAt c) next

private theorem ordinary {Γ : Core} {c next : Conf}
    (other : ∀ env stk, c ≠ (.eval .readInt env, stk)) (h : step Γ c = some next) :
    cek Γ c = .tick (outputAt c) next := by
  rcases c with ⟨m, stk⟩
  cases m with
  | ret => simp only [cek, h]
  | eval body env =>
    cases body <;> first | exact absurd rfl (other env stk) | simp only [cek, h]

/-- Every bounded run of the old interpreter has a path recording exactly
the consumed inputs, even if it did not reach a return. -/
theorem path_of_trun (Γ : Core) (fuel : Nat) (c : Conf) (ins : List Int) :
    ∃ events, Path (cek Γ) c events (trun fuel Γ (c, ins)).1 ∧
      ins = replies events ++ (trun fuel Γ (c, ins)).2 := by
  induction fuel generalizing c ins with
  | zero => exact ⟨[], .refl _, rfl⟩
  | succ n ih =>
    by_cases read : ∃ env stk, c = (.eval .readInt env, stk)
    · obtain ⟨env, stk, rfl⟩ := read
      cases ins with
      | nil => exact ⟨[], .refl _, rfl⟩
      | cons a rest =>
        obtain ⟨events, path, eq⟩ := ih (.ret (.int a), stk) rest
        exact ⟨.reply () a :: events, .read rfl path, congrArg (a :: ·) eq⟩
    · have other : ∀ env stk, c ≠ (.eval .readInt env, stk) := fun e k h => read ⟨e, k, h⟩
      cases h : step Γ c with
      | none =>
        rw [trun_succ_none (by rw [tstep_not_readInt Γ other, h]; rfl)]
        exact ⟨[], .refl _, rfl⟩
      | some next =>
        have advance : tstep Γ (c, ins) = some (next, ins) := by
          rw [tstep_not_readInt Γ other, h]
          rfl
        rw [trun_succ_some advance]
        obtain ⟨events, path, eq⟩ := ih next ins
        have action := ordinary other h
        cases out : outputAt c with
        | none => exact ⟨events, .silent (out ▸ action) path, eq⟩
        | some o => exact ⟨.output o :: events, .emit (out ▸ action) path, eq⟩

/-- Lift the original integer recording without assuming that all supplied
inputs were consumed. -/
theorem recorded (Γ : Core) (fuel : Nat) (c : Comp) (ins : List Int) :
    ∃ events, Path (cek Γ) (load c) events (record fuel Γ c ins).result ∧
      replies events = (record fuel Γ c ins).trace := by
  obtain ⟨events, path, eq⟩ := path_of_trun Γ fuel (load c) ins
  refine ⟨events, path, ?_⟩
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  unfold record tload
  simp only
  rw [show ins.length - (trun fuel Γ (load c, ins)).2.length =
    (replies events).length by omega]
  conv => rhs; arg 2; rw [eq]
  simp

/-- The ordinary CEK result and every observed input and output survive
checked replay. Fuel exhaustion and missing input cannot witness a return. -/
theorem cek_faithful {Γ : Core} {fuel : Nat} {c : Comp} {ins : List Int} {v : Rv}
    (returned : (record fuel Γ c ins).result = (.ret v, [])) :
    ∃ events, replies events = (record fuel Γ c ins).trace ∧
      ∃ bound, ∀ n ≥ bound, check (cek Γ) n (load c) events = some (events, (.ret v, [])) := by
  obtain ⟨events, path, eq⟩ := recorded Γ fuel c ins
  rw [returned] at path
  exact ⟨events, eq, faithful path rfl⟩

/-- Two CEK recordings whose consumed answers first differ after shared
have identical observations up to the edit and the same suspended read.
The two computations may use different budgets or stop after different reads. -/
theorem cek_branch {Γ : Core} {c : Comp} {m n : Nat} {ins ins' shared xs ys : List Int}
    {a b : Int} (changed : a ≠ b)
    (left : (record m Γ c ins).trace = shared ++ a :: xs)
    (right : (record n Γ c ins').trace = shared ++ b :: ys) :
    ∃ es fs, Path (cek Γ) (load c) es (record m Γ c ins).result ∧
      Path (cek Γ) (load c) fs (record n Γ c ins').result ∧
      Fork (cek Γ) (load c) shared a b es fs ∧
      ∃ i, es.take i = fs.take i ∧ replies (es.take i) = shared ∧ es[i]? ≠ fs[i]? := by
  obtain ⟨es, parent, hp⟩ := recorded Γ m c ins
  obtain ⟨fs, child, hc⟩ := recorded Γ n c ins'
  have fork := branch parent child (hp.trans left) (hc.trans right)
  exact ⟨es, fs, parent, child, fork, fork.first changed⟩

end Prism.TraceReplay
