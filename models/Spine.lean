import Specialize

/- Control-flow validation for a structurally recursive guest. The observation
boundary is outside an immutable partial configuration handler. Reads served
by that handler are private. Forwarded requests and answers remain visible. -/
namespace Specialize.Spine

inductive Action where
  | next | stop | output | read
  | fixed (key : Int) (answer : Option Int)
  deriving DecidableEq

structure Arm where
  width : Nat
  action : Action
  body : Expr

structure Program where
  base : Expr
  arms : List Arm

abbrev Row := Nat × List Int
abbrev Config := Int → Option (Option Int)
abbrev Live := Int → Option Int

inductive Event where
  | output (v : Int)
  | request (key : Int) (answer : Option Int)
  deriving DecidableEq

inductive Result where
  | done (r : Outcome)
  | missing (key : Int)
  | malformed
  deriving DecidableEq

abbrev Observation := List Event × Result
abbrev K := Int → Observation

def respond (key : Int) (v : Option Int) (k : K) : Observation :=
  match v with
  | some n => k n
  | none => ([], .missing key)

def record (e : Event) (r : Observation) : Observation := (e :: r.1, r.2)

def perform (cfg : Config) (live : Live) (a : Action) (r : Outcome) (k : K) : Observation :=
  match r with
  | .value v =>
    match a with
    | .next => k v
    | .stop => ([], .done (.value v))
    | .output => record (.output v) (k v)
    | .read =>
      match cfg v with
      | some answer => respond v answer k
      | none => record (.request v (live v)) (respond v (live v) k)
    | .fixed key answer => respond key answer k
  | fault => ([], .done fault)

theorem fixed_read {cfg : Config} {key : Int} {answer : Option Int}
    (h : cfg key = some answer) (live : Live) (k : K) :
    perform cfg live .read (.value key) k =
      perform cfg live (.fixed key answer) (.value key) k := by
  simp [perform, h]

def dynamic (width : Nat) (i : Int) : Bool := decide (0 ≤ i ∧ i.toNat < width)

def armFacts (s : Facts) (width : Nat) : Facts :=
  fun i => if dynamic width i then some none else s i

def payload (vs : List Int) : Env :=
  fun i => if dynamic vs.length i then vs[i.toNat]? else none

def empty : Facts := fun _ => none
def closed : Env := fun _ => none

def walk (p : Program) (s : Facts) (cfg : Config) (live : Live) : List Row → K
  | [], x => ([], .done (eval x (fill s closed) p.base))
  | (tag, vs) :: rest, x =>
    match p.arms[tag]? with
    | none => ([], .malformed)
    | some arm =>
      if arm.width = vs.length then
        let env := fill (armFacts s arm.width) (payload vs)
        perform cfg live arm.action (eval x env arm.body) (walk p s cfg live rest)
      else ([], .malformed)

def validAction (cfg : Config) (before after : Action) (e : Expr) : Bool :=
  match after with
  | .fixed key v =>
    decide (before = .read ∧ e = .num key ∧ cfg key = some v)
  | _ => decide (before = after)

theorem action_sound {cfg : Config} {a b : Action} {e : Expr}
    (h : validAction cfg a b e = true) (x : Int) (env : Env) (live : Live) (k : K) :
    perform cfg live a (eval x env e) k = perform cfg live b (eval x env e) k := by
  cases b <;> simp [validAction] at h
  all_goals try subst a
  all_goals try rfl
  obtain ⟨rfl, rfl, eq⟩ := h
  exact fixed_read eq live k

def armOK (s : Facts) (cfg : Config) (a b : Arm) (t : Trace) : Bool :=
  decide (a.width = b.width) && check (armFacts s a.width) a.body b.body t &&
    validAction cfg a.action b.action b.body

/-- A removed key computation terminates with the exact key for every
accumulator and payload. Evaluation is structural on finite guest terms.
Even a recorded miss requires this proof before eliminating the read. -/
theorem fixed_key_total {s : Facts} {cfg : Config} {a b : Arm} {t : Trace}
    {key : Int} {answer : Option Int}
    (ok : armOK s cfg a b t = true) (fixed : b.action = .fixed key answer)
    (x : Int) (env : Env) :
    eval x (fill (armFacts s a.width) env) a.body = .value key := by
  simp only [armOK, Bool.and_eq_true] at ok
  have h := ok.2
  simp only [validAction, fixed, decide_eq_true_eq] at h
  rw [check_sound ok.1.2, h.2.1]
  rfl

def armsOK (s : Facts) (cfg : Config) : List Arm → List Arm → List Trace → Bool
  | [], [], [] => true
  | a :: as', b :: bs, t :: ts => armOK s cfg a b t && armsOK s cfg as' bs ts
  | _, _, _ => false

private theorem select_arm {s : Facts} {cfg : Config} {as' bs : List Arm} {ts : List Trace}
    (h : armsOK s cfg as' bs ts = true) (tag : Nat) :
    match as'[tag]?, bs[tag]? with
    | none, none => True
    | some a, some b => ∃ t, armOK s cfg a b t = true
    | _, _ => False := by
  induction as' generalizing bs ts tag with
  | nil =>
    cases bs <;> cases ts <;> simp_all [armsOK]
  | cons a rest ih =>
    cases bs <;> cases ts <;> simp [armsOK] at h
    cases tag with
    | zero => exact ⟨_, h.1⟩
    | succ n => exact ih h.2 n

private theorem blank (width : Nat) (env : Env) : fill (armFacts empty width) env = env := by
  funext i
  simp [armFacts, fill, empty]

theorem walk_sound {s : Facts} {cfg : Config} {p q : Program} {t : Trace} {ts : List Trace}
    (base : check s p.base q.base t = true) (arms : armsOK s cfg p.arms q.arms ts = true)
    (live : Live) (rows : List Row) : walk p s cfg live rows = walk q empty cfg live rows := by
  induction rows with
  | nil =>
    funext x
    simp only [walk, check_sound base]
    rfl
  | cons row rest ih =>
    obtain ⟨tag, vs⟩ := row
    funext x
    have sel := select_arm arms tag
    simp only [walk, ih]
    cases hp : p.arms[tag]? <;> cases hq : q.arms[tag]? <;> simp [hp, hq] at sel
    · rfl
    obtain ⟨trace, h⟩ := sel
    simp only [armOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [blank, check_sound h.1.2, ← h.1.1, action_sound h.2]

-- A peeled instruction has no field inputs. Its trace must establish the
-- specialized body using exactly the static row at the head of the spine.
structure Step where
  action : Action
  body : Expr
  trace : Trace

def pin (s : Facts) (vs : List Int) : Facts :=
  fun i => if dynamic vs.length i then some (payload vs i) else s i

private theorem pin_eq (s : Facts) (vs : List Int) :
    fill (pin s vs) closed = fill (armFacts s vs.length) (payload vs) := by
  funext i
  by_cases h : dynamic vs.length i = true <;> simp [fill, pin, armFacts, closed, payload, h]
  cases vs[i.toNat]? <;> rfl

def peelOK (s : Facts) (p : Program) : List Row → List Step → Bool
  | _, [] => true
  | [], _ :: _ => false
  | (tag, vs) :: rest, u :: us =>
    match p.arms[tag]? with
    | some a => decide (a.width = vs.length ∧ a.action = u.action) &&
        check (pin s vs) a.body u.body u.trace &&
        (match u.action with
        | .next => peelOK s p rest us
        | .stop => us.isEmpty
        | _ => false)
    | none => false

def steps (cfg : Config) (live : Live) (k : K) : List Step → K
  | [], x => k x
  | u :: us, x => perform cfg live u.action (eval x closed u.body) (steps cfg live k us)

theorem peel_sound {s : Facts} {p : Program} {known : List Row} {us : List Step}
    (h : peelOK s p known us = true) (cfg : Config) (live : Live) (rows : List Row) :
    walk p s cfg live (known ++ rows) =
      steps cfg live (walk p s cfg live (known.drop us.length ++ rows)) us := by
  induction us generalizing known with
  | nil => simp [steps]
  | cons u us ih =>
    cases known with
    | nil => contradiction
    | cons row rest =>
      obtain ⟨tag, vs⟩ := row
      simp only [peelOK] at h
      split at h
      · rename_i a ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have ev := fun x => check_sound h.1.2 x closed
        simp only [pin_eq] at ev
        funext x
        simp only [List.cons_append, walk, ha, h.1.1.1, h.1.1.2, ite_true, ev,
          List.length_cons, List.drop_succ_cons, steps]
        cases hu : u.action <;> simp [hu] at h
        · rw [ih h.2]
        · cases eval x closed u.body <;> rfl
      · contradiction

def accepts (s : Facts) (cfg : Config) (p q : Program) (t : Trace) (ts : List Trace)
    (known : List Row) (us : List Step) : Bool :=
  check s p.base q.base t && armsOK s cfg p.arms q.arms ts && peelOK s p known us

theorem traversal_sound {s : Facts} {cfg : Config} {p q : Program} {t : Trace}
    {ts : List Trace} {known : List Row} {us : List Step}
    (h : accepts s cfg p q t ts known us = true) (live : Live) (rows : List Row) :
    walk p s cfg live (known ++ rows) =
      steps cfg live (walk q empty cfg live (known.drop us.length ++ rows)) us := by
  simp only [accepts, Bool.and_eq_true] at h
  rw [peel_sound h.2, walk_sound h.1.1 h.1.2]

end Specialize.Spine

namespace Specialize.Spine.Recording

-- The read handler sees the guest after private lookups. A continuation may
-- branch on the answer. Emission and termination do not advance the cursor.
inductive Guest where
  | done (r : Result)
  | emit (value : Int) (rest : Guest)
  | ask (key : Int) (resume : Option Int → Guest)

abbrev Frame := Int × Option Int
inductive Policy where
  | closed | forward
inductive Exit where
  | done (r : Result)
  | mismatch (expected actual : Int)
  | exhausted (key : Int)

abbrev Report := List Event × Nat × Exit
abbrev Handler := Int → (Option Int → Report) → Report

def prepend (e : Event) (r : Report) : Report := (e :: r.1, r.2)

def suffix (policy : Policy) (live : Live) (i : Nat) : Handler :=
  fun key resume =>
    match policy with
    | .closed => ([], i, .exhausted key)
    | .forward => prepend (.request key (live key)) (resume (live key))

-- Reference machine consumes the head of the remaining input.
def stream (policy : Policy) (live : Live) : Guest → List Frame → Nat → Report
  | .done r, _, i => ([], i, .done r)
  | .emit v rest, tape, i => prepend (.output v) (stream policy live rest tape i)
  | .ask k next, [], i => suffix policy live i k (fun v => stream policy live (next v) [] i)
  | .ask k next, (expected, v) :: rest, i =>
    if expected = k then stream policy live (next v) rest (i + 1)
    else ([], i, .mismatch expected k)

-- Residual machine specializes the recording to an immutable dispatch table.
def indexed (policy : Policy) (live : Live) (table : Nat → Option Frame) : Guest → Nat → Report
  | .done r, i => ([], i, .done r)
  | .emit v rest, i => prepend (.output v) (indexed policy live table rest i)
  | .ask k next, i =>
    match table i with
    | none => suffix policy live i k (fun v => indexed policy live table (next v) i)
    | some (expected, v) =>
      if expected = k then indexed policy live table (next v) (i + 1)
      else ([], i, .mismatch expected k)

theorem replay_sound (policy : Policy) (live : Live) (tape : List Frame)
    (guest : Guest) (i : Nat) :
    stream policy live guest (tape.drop i) i =
      indexed policy live (fun j => tape[j]?) guest i := by
  induction guest generalizing i with
  | done => rfl
  | emit v rest ih => simp only [stream, indexed, ih]
  | ask k next ih =>
    rw [indexed, ← List.head?_drop]
    cases h : tape.drop i with
    | nil =>
      simp only [List.head?_nil, stream]
      exact congrArg (suffix policy live i k) (funext fun v => by simpa only [h] using ih v i)
    | cons frame rest =>
      obtain ⟨expected, v⟩ := frame
      have tail : tape.drop (i + 1) = rest := by rw [← List.drop_drop, h]; rfl
      simp only [List.head?_cons, stream]
      split
      · simpa only [tail] using ih v (i + 1)
      · rfl

end Specialize.Spine.Recording
