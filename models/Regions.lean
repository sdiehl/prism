/- Clean exits in Lower.Provenance, projected onto one activation.

   Addresses include immediate values as isolated vertices. The final graph
   contains every pointer the runtime can follow, including captures. Region
   identities denote activations, so two invocations of one installer differ.
   A surviving root is either the result or live at entry. Foreign calls and
   writes must respect the frame below and cannot retain extra roots.
   This is a model of the checker. It assumes faithful lowering, the scalar
   representation contract and the checked handler's identity return. -/
namespace Prism.Regions

abbrev Addr := Nat
abbrev Region := Nat
abbrev Env (α : Type) := Nat → α

structure Heap where
  owner : Addr → Option Region
  edge : Addr → Addr → Prop

inductive Path (h : Heap) : Addr → Addr → Prop where
  | here {x} : Path h x x
  | via {x y z} : h.edge x y → Path h y z → Path h x z

variable {h : Heap} {r : Region} {x y z : Addr}

def Safe (h : Heap) (r : Region) (x : Addr) : Prop :=
  ∀ ⦃z⦄, Path h x z → h.owner z ≠ some r

-- Entry storage includes all outer arenas. Pure code may share or discard
-- old edges. No mutation, reuse or foreign write may install a younger edge.
structure Frame (h : Heap) (r : Region) (old : Addr → Prop) : Prop where
  fresh : ∀ ⦃x⦄, old x → h.owner x ≠ some r
  closed : ∀ ⦃x y⦄, old x → h.edge x y → old y

variable {old : Addr → Prop}

theorem Frame.safe (frame : Frame h r old) (hx : old x) : Safe h r x := by
  intro z path
  induction path with
  | here => exact frame.fresh hx
  | via edge _ ih => exact ih (frame.closed hx edge)

theorem Safe.field (parent : Safe h r x) (edge : h.edge x y) : Safe h r y :=
  fun _ path => parent (.via edge path)

def Leaf (h : Heap) (x : Addr) : Prop :=
  h.owner x = none ∧ ∀ y, ¬ h.edge x y

theorem Leaf.safe (leaf : Leaf h x) : Safe h r x := by
  intro z path
  cases path with
  | here => simp [leaf.1]
  | via edge _ => exact False.elim (leaf.2 _ edge)

-- The three abstract outcomes collapse to the one bit consumed by
-- independent_result. Both local storage and unknown provenance mean false.
inductive Expr where
  | var (i : Nat)
  | leaf
  | product
  | unknown
  | closure (captures : List Nat)
  | bind (i : Nat) (rhs body : Expr)
  | field (parent : Expr)
  | choice (left right : Expr)

def put {α : Type} (env : Env α) (i : Nat) (value : α) : Env α :=
  fun j => if j = i then value else env j

-- A switch is a choice of arms, each binding its own projections.
def outside (env : Env Bool) : Expr → Bool
  | .var i => env i
  | .leaf => true
  | .product | .unknown => false
  | .closure xs => xs.all env
  | .bind i a b => outside (put env i (outside env a)) b
  | .field a => outside env a
  | .choice a b => outside env a && outside env b

-- A concrete execution chooses one branch. Unknown computations may yield
-- any address. A closure's environment must describe every outgoing edge.
inductive Eval (h : Heap) : Env Addr → Expr → Addr → Prop where
  | var {ρ i} : Eval h ρ (.var i) (ρ i)
  | leaf {ρ x} : Leaf h x → Eval h ρ .leaf x
  | product {ρ x} : Eval h ρ .product x
  | unknown {ρ x} : Eval h ρ .unknown x
  | closure {ρ xs x} : h.owner x = none →
      (∀ y, h.edge x y → ∃ i ∈ xs, ρ i = y) → Eval h ρ (.closure xs) x
  | bind {ρ i a b x y} : Eval h ρ a x → Eval h (put ρ i x) b y →
      Eval h ρ (.bind i a b) y
  | field {ρ a x y} : Eval h ρ a x → h.edge x y → Eval h ρ (.field a) y
  | left {ρ a b x} : Eval h ρ a x → Eval h ρ (.choice a b) x
  | right {ρ a b x} : Eval h ρ b x → Eval h ρ (.choice a b) x

def Sound (h : Heap) (r : Region) (ρ : Env Addr) (env : Env Bool) : Prop :=
  ∀ i, env i = true → Safe h r (ρ i)

variable {ρ : Env Addr} {a : Expr}

theorem outside_sound (run : Eval h ρ a x) {env : Env Bool}
    (ok : Sound h r ρ env) (check : outside env a = true) : Safe h r x := by
  induction run generalizing env with
  | var => exact ok _ check
  | leaf scalar => exact scalar.safe
  | product | unknown => contradiction
  | closure heap covers =>
    intro z path
    cases path with
    | here => simp [heap]
    | via edge rest =>
      obtain ⟨i, member, rfl⟩ := covers _ edge
      exact ok i (List.all_eq_true.mp check i member) rest
  | @bind _ i _ _ _ _ _ _ first second =>
    apply second _ check
    intro j
    by_cases same : j = i
    · subst j
      simpa [put] using first ok
    · simpa [put, same] using ok j
  | field _ edge ih => exact (ih ok check).field edge
  | left _ ih => exact ih ok (Bool.and_eq_true_iff.mp check).1
  | right _ ih => exact ih ok (Bool.and_eq_true_iff.mp check).2

-- Only scalar representations and a forwarding handler with an independently
-- checked result qualify. A copy or cleanup has no clean-exit witness.
inductive Clean (h : Heap) (ρ : Env Addr) (x : Addr) : Prop where
  | scalar : Leaf h x → Clean h ρ x
  | outsideResult {a : Expr} : Eval h ρ a x → outside (fun _ => true) a = true →
      Clean h ρ x

theorem clean_exit (frame : Frame h r old) (entry : ∀ i, old (ρ i))
    (checked : Clean h ρ x) (survives : old y ∨ y = x)
    (path : Path h y z) : h.owner z ≠ some r := by
  rcases survives with older | rfl
  · exact frame.safe older path
  cases checked with
  | scalar leaf => exact leaf.safe path
  | outsideResult run proof =>
    exact outside_sound run (r := r) (fun i _ => frame.safe (entry i)) proof path

end Prism.Regions
