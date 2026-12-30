import Tc.Syntax

namespace Prism.Tc

/-! Structural equality for nested inductives, including the list of children.
The decision procedure only uses constructor disjointness and injectivity. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

mutual

private def decTy (a b : Ty) : Decidable (a = b) := by
  cases a <;> cases b
  all_goals try exact isTrue rfl
  all_goals try exact isFalse (by intro h; contradiction)
  all_goals refine @decidable_of_iff' _ _ (by
                     simp only [Ty.fun.injEq, Ty.tuple.injEq, Ty.row.injEq, Ty.app.injEq, Ty.con.injEq, Ty.var.injEq, Ty.exist.injEq, Ty.forallE.injEq, Ty.rowForall.injEq, Ty.nat.injEq]
                     rfl)
                     ?_
  all_goals try refine @instDecidableAnd _ _ ?_ ?_
  all_goals try refine @instDecidableAnd _ _ ?_ ?_
  all_goals first | apply decRow | apply decTy | apply decTys | infer_instance

private def decRow (a b : Row) : Decidable (a = b) := by
  cases a <;> cases b
  all_goals try exact isTrue rfl
  all_goals try exact isFalse (by intro h; contradiction)
  all_goals refine @decidable_of_iff' _
                     _ (by simp only [Row.var.injEq, Row.extend.injEq, Row.exist.injEq]; rfl)
                     ?_
  all_goals try refine @instDecidableAnd _ _ ?_ ?_
  all_goals try refine @instDecidableAnd _ _ ?_ ?_
  all_goals first | apply decRow | apply decTys | infer_instance

private def decTys (a b : List Ty) : Decidable (a = b) := by
  cases a <;> cases b
  all_goals try exact isTrue rfl
  all_goals try exact isFalse (by intro h; contradiction)
  all_goals refine @decidable_of_iff' _ _ (by simp only [List.cons.injEq]; rfl) ?_
  all_goals refine @instDecidableAnd _ _ (decTy _ _) (decTys _ _)

end

local instance : DecidableEq Row := decRow

local instance : DecidableEq Ty := decTy

/-- Closed rows compare after stable sorting, retaining every copy of a label. -/
inductive RowEq : Row → Row → Prop where
  | refl : RowEq r r
  | canonical : canonicalRow (rowLabels r) (rowTail r) = canonicalRow (rowLabels s) (rowTail s) →
    RowEq r s

mutual

/-- Congruence for first-order type constructors, including latent effects. -/
inductive TyEq : Ty → Ty → Prop where
  | refl : TyEq t t
  | row : RowEq r s → TyEq (.row r) (.row s)

  | function : ArgsEq ps qs → RowEq r s → TyEq t u → TyEq (.fun ps r t) (.fun qs s u)
  | con : ArgsEq xs ys → TyEq (.con c xs) (.con c ys)
  | tuple : ArgsEq xs ys → TyEq (.tuple xs) (.tuple ys)
  | app : TyEq f g → TyEq x y → TyEq (.app f x) (.app g y)

/-- Parameters compare positionally and have the same arity. -/
inductive ArgsEq : List Ty → List Ty → Prop where
  | nil : ArgsEq [] []
  | cons : TyEq t u → ArgsEq ts us → ArgsEq (t :: ts) (u :: us)

end

/-- A row's terminal carries no labels: `rowTail` recurses past every
`extend`, and the three terminal constructors all have empty label lists. -/
theorem rowLabels_rowTail : (r : Row) → rowLabels (rowTail r) = []
  | .empty => rfl
  | .var _ => rfl
  | .exist _ => rfl
  | .extend _ _ rest => rowLabels_rowTail rest

theorem rowTail_rowTail : (r : Row) → rowTail (rowTail r) = rowTail r
  | .empty => rfl
  | .var _ => rfl
  | .exist _ => rfl
  | .extend _ _ rest => rowTail_rowTail rest

/-- The canonical form is sorted by key. Rows are multisets, so the invariant is
sorted-by-key with repeats permitted (the former no-duplicate law does not hold
once `mask<E>` can repeat a label). -/
theorem labelLe_trans
    (a b c : String × List Ty) : labelLe a b = true → labelLe b c = true → labelLe a c = true := by
  simp only [labelLe, decide_eq_true_eq]
  exact String.le_trans

theorem labelLe_total (a b : String × List Ty) : (labelLe a b || labelLe b a) = true := by
  simp only [labelLe, Bool.or_eq_true, decide_eq_true_eq]
  exact String.le_total (labelKey a) (labelKey b)

private abbrev Label := String × List Ty

-- Insert before ties. A repeated effect keeps its original argument order.
private def insertLabel (x : Label) : List Label → List Label
  | [] => [x]
  | y :: ys => if labelLe x y then x :: y :: ys else y :: insertLabel x ys

private theorem insert_at_split
    (x : Label)
    (before after : List Label)
    (h₁ : ∀ y ∈ before, (!labelLe x y) = true)
    (h₂ : (before ++ x :: after).Pairwise (fun a b => labelLe a b = true)) :
    insertLabel x (before ++ after) = before ++ x :: after := by
  induction before with
    | nil =>
      cases after with
        | nil => rfl
        | cons y ys =>
          have h := (List.pairwise_cons.mp h₂).1 y List.mem_cons_self
          simp [insertLabel, h]
    | cons y ys ih =>
      have h := h₁ y List.mem_cons_self
      have rest := ih (fun z hz => h₁ z (List.mem_cons_of_mem _ hz)) (List.pairwise_cons.mp h₂).2
      simp at h
      simp [insertLabel, h, rest]

-- The model uses merge sort. Insertion sort reduces inside the kernel,
-- so concrete examples can use decide without trusting native evaluation.
private def sortLabels (xs : List Label) := xs.foldr insertLabel []

private theorem sortLabels_eq (xs : List Label) : sortLabels xs = xs.mergeSort labelLe := by
  induction xs with
    | nil => simp [sortLabels]
    | cons x xs ih =>
      obtain ⟨before, after, h, tail, lt⟩ := List.mergeSort_cons labelLe_trans labelLe_total x xs
      have sorted := List.pairwise_mergeSort labelLe_trans labelLe_total (x :: xs)
      rw [h] at sorted
      change insertLabel x (sortLabels xs) = _
      rw [ih, tail, h]
      exact insert_at_split x before after lt sorted

/-- Normalize the labels while keeping the original tail. -/
def orderedRow (r : Row) : Row :=
  (sortLabels (rowLabels r)).foldr (fun l acc => .extend l.1 l.2 acc) (rowTail r)

private theorem orderedRow_eq (r : Row) : orderedRow r = canonicalRow (rowLabels r) (rowTail r) := by
  simp [orderedRow, canonicalRow, sortLabels_eq, rowLabels_rowTail, rowTail_rowTail]

/-- A successful comparison carries a proof about the original rows. -/
def rowWitness (r s : Row) : Option (PLift (RowEq r s)) :=
  if h : orderedRow r =
    orderedRow s then some ⟨.canonical (by simpa only [orderedRow_eq] using h)⟩ else none

mutual

/-- Check the residual types independently of the search for a substitution. -/
def typeWitness : (t u : Ty) → Option (PLift (TyEq t u))
  | .fun ps r t, .fun qs s u =>
    do
      let hp ← argsWitness ps qs
      let hr ← rowWitness r s
      let ht ← typeWitness t u
      return ⟨.function hp.down hr.down ht.down⟩
  | .con c xs, .con d ys =>
    do
      let h ← argsWitness xs ys
      if e : c = d then
        some ⟨e ▸ TyEq.con (c := c) h.down⟩
      else
        none
  | .tuple xs, .tuple ys =>
    do
      let h ← argsWitness xs ys
      return ⟨.tuple h.down⟩
  | .app f x, .app g y =>
    do
      let hf ← typeWitness f g
      let hx ← typeWitness x y
      return ⟨.app hf.down hx.down⟩
  | .row r, .row s =>
    do
      let h ← rowWitness r s
      return ⟨.row h.down⟩
  | t, u => if h : t = u then some ⟨h ▸ TyEq.refl (t := t)⟩ else none

/-- Check every pair and reject unmatched arguments. -/
def argsWitness : (xs ys : List Ty) → Option (PLift (ArgsEq xs ys))
  | [], [] => some ⟨.nil⟩
  | x :: xs, y :: ys =>
    do
      let h ← typeWitness x y
      let hs ← argsWitness xs ys
      return ⟨.cons h.down hs.down⟩
  | _, _ => none

end

end Prism.Tc
