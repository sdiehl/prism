/- A validating interpreter for the pure, finite integer guest. Each
successful replay constructs its own proof. Neither the producer nor the
choice to specialize is trusted. -/
namespace Specialize

-- Small magnitudes need no construction of the large bound. Both signs
-- use the same strict limit, including the asymmetric immediate boundary.
set_option exponentiation.threshold 512 in
set_option maxRecDepth 2048 in
theorem magnitude_guard (n : Int) :
    (let size := if n < 0 then -n else n
     size ≤ 4611686018427387903 ∨ size < 2 ^ 512) ↔
    -(2 ^ 512) < n ∧ n < 2 ^ 512 := by
  have h : (4611686018427387903 : Int) < 2 ^ 512 := by decide
  dsimp only
  split <;> omega

inductive Op where
  | plus | minus | times | divide | remainder
  deriving DecidableEq

inductive Expr where
  | num (n : Int)
  | input
  | slot (k : Int)
  | binary (op : Op) (a b : Expr)
  | ifLess (a b yes no : Expr)
  | bind (k : Int) (rhs body : Expr)
  deriving DecidableEq

inductive Trace where
  | literal (n : Int)
  | dynamic
  | lookup (k v : Int)
  | reference (k : Int)
  | fold (op : Op) (a b : Trace) (n : Int)
  | keep (op : Op) (a b : Trace)
  | select (a b : Trace) (yes : Bool) (arm : Trace)
  | branch (a b yes no : Trace)
  | substitute (k : Int) (rhs body : Trace)
  | share (k : Int) (rhs body : Trace)

inductive Outcome where
  | value (n : Int)
  | unbound (k : Int)
  | divisionByZero
  | remainderByZero
  deriving DecidableEq

def seq (r : Outcome) (f : Int → Outcome) : Outcome :=
  match r with
  | .value n => f n
  | fault => fault

def arithmetic (op : Op) (a b : Int) : Outcome :=
  match op with
  | .plus => .value (a + b)
  | .minus => .value (a - b)
  | .times => .value (a * b)
  | .divide => if b = 0 then .divisionByZero else .value (a.tdiv b)
  | .remainder => if b = 0 then .remainderByZero else .value (a.tmod b)

abbrev Env := Int → Option Int
-- Absent, dynamic, or fixed to an integer.
abbrev Facts := Int → Option (Option Int)

def put {α : Type} (env : Int → α) (k : Int) (v : α) : Int → α :=
  fun j => if j = k then v else env j

def fill (s : Facts) (env : Env) : Env :=
  fun k => match s k with
  | some (some v) => some v
  | _ => env k

-- Structural recursion rules out divergence for this fragment. A fault
-- short-circuits subsequent operands, including the body of a strict let.
def eval (x : Int) (env : Env) : Expr → Outcome
  | .num n => .value n
  | .input => .value x
  | .slot k => match env k with
    | some v => .value v
    | none => .unbound k
  | .binary op a b => seq (eval x env a) fun i =>
      seq (eval x env b) (arithmetic op i)
  | .ifLess a b yes no => seq (eval x env a) fun i =>
      seq (eval x env b) fun j => if i < j then eval x env yes else eval x env no
  | .bind k a body => seq (eval x env a) fun v =>
      eval x (put env k (some v)) body

structure Checked (s : Facts) (source : Expr) where
  tree : Expr
  sound : ∀ x env, eval x (fill s env) source = eval x env tree

private theorem staticPut (s : Facts) (env : Env) (k n : Int) :
    put (fill s env) k (some n) = fill (put s k (some (some n))) env := by
  funext j
  by_cases h : j = k <;> simp [put, fill, h]

private theorem dynamicPut (s : Facts) (env : Env) (k n : Int) :
    put (fill s env) k (some n) = fill (put s k (some none)) (put env k (some n)) := by
  funext j
  by_cases h : j = k <;> simp [put, fill, h]

private def number : Expr → Option Int
  | .num n => some n
  | _ => none

private theorem numeral {e : Expr} {n : Int} (h : number e = some n) :
    e = .num n := by cases e <;> simp_all [number]

def replay (s : Facts) : (e : Expr) → Trace → Option (Checked s e)
  | .num n, .literal m =>
      if n = m then some ⟨.num n, by intros; rfl⟩ else none
  | .input, .dynamic => some ⟨.input, by intros; rfl⟩
  | .slot k, .reference j =>
      if h : k = j ∧ s k = some none then
        some ⟨.slot k, by intros; simp [eval, fill, h.2]⟩
      else none
  | .slot k, .lookup j v =>
      if h : k = j ∧ s k = some (some v) then
        some ⟨.num v, by intros; simp [eval, fill, h.2]⟩
      else none
  | .binary op a b, .keep o l r => do
      guard (o = op)
      let p ← replay s a l
      let q ← replay s b r
      return ⟨.binary op p.tree q.tree, by
        intros; simp only [eval, p.sound, q.sound]⟩
  | .binary op a b, .fold o l r n => do
      guard (o = op)
      let p ← replay s a l
      let q ← replay s b r
      match ha : number p.tree, hb : number q.tree with
      | some i, some j =>
        if h : arithmetic op i j = .value n then
          return ⟨.num n, by
            intros; simp only [eval, p.sound, q.sound, numeral ha, numeral hb]; exact h⟩
        else none
      | _, _ => none
  | .ifLess a b yes no, .branch l r u v => do
      let p ← replay s a l
      let q ← replay s b r
      let t ← replay s yes u
      let f ← replay s no v
      return ⟨.ifLess p.tree q.tree t.tree f.tree, by
        intros; simp only [eval, p.sound, q.sound, t.sound, f.sound]⟩
  | .ifLess a b yes no, .select l r take arm => do
      let p ← replay s a l
      let q ← replay s b r
      match ha : number p.tree, hb : number q.tree with
      | some i, some j =>
        if h : i < j then
          guard (take = true)
          let t ← replay s yes arm
          return ⟨t.tree, by
            intros; simp only [eval, p.sound, q.sound, numeral ha, numeral hb,
              seq, ite_eq_left h, t.sound]⟩
        else
          guard (take = false)
          let f ← replay s no arm
          return ⟨f.tree, by
            intros; simp only [eval, p.sound, q.sound, numeral ha, numeral hb,
              seq, ite_eq_right h, f.sound]⟩
      | _, _ => none
  | .bind k a b, .substitute j l r => do
      guard (k = j)
      let p ← replay s a l
      match ha : number p.tree with
      | some n =>
        let q ← replay (put s k (some (some n))) b r
        return ⟨q.tree, by
          intros; simp only [eval, p.sound, numeral ha, seq, staticPut, q.sound]⟩
      | none => none
  | .bind k a b, .share j l r => do
      guard (k = j)
      let p ← replay s a l
      let q ← replay (put s k (some none)) b r
      return ⟨.bind k p.tree q.tree, by
        intros; simp only [eval, p.sound, dynamicPut, q.sound]⟩
  | _, _ => none

def check (s : Facts) (source residual : Expr) (t : Trace) : Bool :=
  match replay s source t with
  | some p => decide (p.tree = residual)
  | none => false

theorem check_sound {s : Facts} {source residual : Expr} {t : Trace}
    (accepted : check s source residual t = true) (x : Int) (env : Env) :
    eval x (fill s env) source = eval x env residual := by
  unfold check at accepted
  split at accepted
  · rename_i p _
    rw [← of_decide_eq_true accepted]
    exact p.sound x env
  · contradiction

-- A tempting but invalid rewrite evaluates both arms before selecting one.
-- No sound replay can certify hoisting this untaken division into a let.
theorem reject_eager_arm (t : Trace) :
    check (fun _ => none)
      (.ifLess (.num 0) (.num 1) .input (.binary .divide (.num 1) (.num 0)))
      (.bind 0 (.binary .divide (.num 1) (.num 0)) .input) t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have impossible := check_sound h 42 (fun _ => none)
  simp [eval, seq, arithmetic] at impossible

end Specialize
