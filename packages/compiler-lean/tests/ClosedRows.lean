import HandlerProof

open PrismExtract Prism.Tc Forest Unification
open PrismExtract.Solve hiding Subst Row

namespace ClosedRows

-- Observe each name independently, retaining all occurrences in order.
abbrev Payloads := List (String × List Ty)
def view (σ : Subst) (q : String) : Payloads → List (List Ty)
  | [] => []
  | (key, ts) :: rest =>
      if q = key then ts.map (applyTy σ) :: view σ q rest else view σ q rest

inductive Labels (n : Nat) : List Label → Payloads → Prop where
  | nil : Labels n [] []
  | cons : Items (In n) xs ts → Labels n ys us →
      Labels n (.Label key xs :: ys) ((key, ts) :: us)

variable {n m : Nat} {s t : Heap} {σ τ : Subst}

theorem mapExtend (e : Extends σ τ) (ha : Items (In n) xs as) (hb : Items (In n) ys bs)
    (eq : as.map (applyTy σ) = bs.map (applyTy σ)) :
    as.map (applyTy τ) = bs.map (applyTy τ) := by
  have v := e (.tuple ha) (.tuple hb) (by simp only [applyTy, eq])
  simpa only [applyTy, Ty.tuple.injEq] using v

theorem zonked (v : Valid n s σ) (ls : Labels n xs as)
    (h : Done s (zonk_labels m xs) t ys) :
    t = s ∧ ∃ bs, Labels n ys bs ∧
      ∀ τ, Extends σ τ → ∀ q, view τ q bs = view τ q as := by
  induction m generalizing xs as ys t with
  | zero => cases h
  | succ m ih =>
    cases ls with
    | nil => cases h; exact ⟨rfl, [], .nil, by intros; rfl⟩
    | cons args rest =>
      simp only [zonk_labels, pureBind] at h
      obtain ⟨_, _, one, more⟩ := splitRun h
      obtain ⟨_, _, z, done⟩ := splitRun one
      cases done
      obtain ⟨rfl, norm⟩ := (normal v m).2 args z
      obtain ⟨_, _, tail, done⟩ := splitRun more
      cases done
      obtain ⟨rfl, bs, hb, eq⟩ := ih rest tail
      have hargs := norm.weaken (Q := In n) (fun _ f => f.1)
      refine ⟨rfl, _, .cons hargs hb, ?_⟩
      intro τ e q
      have he := e (.tuple hargs) (.tuple args) (by
        have stable := (Shape.tuple norm).fixed (δ := σ) (fun _ f => v.fixed f)
        rw [stable, applyTy])
      simp only [applyTy, Ty.tuple.injEq] at he
      simp only [view, he, eq τ e]

def Ordered (vs : Payloads) := vs.Pairwise (fun a b => ¬ b.1 < a.1)

theorem appendView (τ : Subst) (q : String) (xs ys : Payloads) :
    view τ q (xs ++ ys) = view τ q xs ++ view τ q ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.cons_append, view, ih]; split <;> rfl

theorem missing (q : String) (us : Payloads) (τ : Subst)
    (h : ∀ a ∈ us, q ≠ a.1) : view τ q us = [] := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [view, ite_eq_right (h _ (.head _))]
    exact ih (fun a ha => h a (.tail _ ha))

theorem inserted (args : Items (In n) xs ts) (ls : Labels n ys us) (sorted : Ordered us)
    (h : Done s (@insert_label Sol m (.Label name xs) ys) t zs) :
    t = s ∧ ∃ vs, Labels n zs vs ∧ Ordered vs ∧ vs.Perm ((name,ts)::us) ∧
      ∀ τ q, view τ q vs = view τ q us ++ view τ q [(name, ts)] := by
  induction m generalizing ys us t zs with
  | zero => cases h
  | succ m ih =>
    cases ls with
    | nil => cases h; exact ⟨rfl, _, .cons args .nil, by simp [Ordered], .refl _, by intros; rfl⟩
    | @cons ys' us' rest more key head tail =>
      obtain ⟨bound, ordered⟩ := List.pairwise_cons.mp sorted
      rw [insert_label] at h
      obtain ⟨_, flag, cmp, run⟩ := splitRun h
      cases m with
      | zero => cases cmp
      | succ k =>
        simp only [label_lt, pureBind] at cmp
        cases cmp
        by_cases lt : name < key
        · simp [lt] at run
          cases run
          have low : ∀ p ∈ (key, us') :: more, name < p.1 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | mem
            · exact lt
            · exact Std.lt_of_lt_of_le lt (Std.not_lt.mp (bound p mem))
          refine ⟨rfl, _, .cons args (.cons head tail),
            List.pairwise_cons.mpr ⟨fun p hp => fun rev => Std.lt_irrefl (Std.lt_trans (low p hp) rev), sorted⟩, .refl _, ?_⟩
          intro τ q
          by_cases eq : q = name
          · subst q
            have no := missing name τ (fun p hp => fun e =>
              Std.lt_irrefl (show name < name by have := low p hp; rwa [← e] at this)) (us := (key, us') :: more)
            rw [view, no]; simp [view]
          · rw [view, ite_eq_right eq]; simp [view, eq]
        · have no : decide ((if name == key then (0:Int) else 1) < 0) = false := by
            split <;> decide
          simp only [ite_eq_right lt, no, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨_, _, ins, done⟩ := splitRun run
          cases done
          obtain ⟨rfl, vs, sub, ord, perm, eq⟩ := ih tail ordered ins
          refine ⟨rfl, _, .cons head sub, List.pairwise_cons.mpr ⟨?_, ord⟩,
            (perm.cons _).trans (.swap _ _ _), ?_⟩
          · intro p hp
            rcases List.mem_cons.mp (perm.mem_iff.mp hp) with rfl | mem
            · exact lt
            · exact bound p mem
          · intro τ q; rw [view, view, eq]; split <;> rfl

theorem sortedFold (ls : Labels n xs as) (base : Labels n ys bs) (ord : Ordered bs)
    (h : Done s (@PrismExtract.Data.List.foldl (List Label) Label Sol m
      (fun acc l => insert_label k l acc) ys xs) t zs) :
    t = s ∧ ∃ cs, Labels n zs cs ∧ Ordered cs ∧ ∀ τ q, view τ q cs = view τ q bs ++ view τ q as := by
  induction m generalizing xs as ys bs t with
  | zero => cases h
  | succ m ih =>
    cases ls with
    | nil => cases h; exact ⟨rfl, _, base, ord, by simp [view]⟩
    | cons args rest =>
      rw [PrismExtract.Data.List.foldl] at h
      obtain ⟨_, _, ins, more⟩ := splitRun h
      obtain ⟨rfl, _, mid, ordered, _, eq⟩ := inserted args base ord ins
      obtain ⟨rfl, _, out, ordOut, ev⟩ := ih rest mid ordered more
      refine ⟨rfl, _, out, ordOut, ?_⟩
      intro τ q
      rw [ev, eq, List.append_assoc, ← appendView]
      rfl

theorem prepared (v : Valid n s σ) (ls : Labels n xs as)
    (h : Done s ((zonk_row m (.Row xs .TailClosed)).bind (row_sorted m)) t r) :
    t = s ∧ ∃ ys bs, r = .Row ys .TailClosed ∧ Labels n ys bs ∧
      ∀ τ, Extends σ τ → ∀ q, view τ q bs = view τ q as := by
  cases m with
  | zero => cases h
  | succ m =>
    obtain ⟨_, _, z, sort⟩ := splitRun h
    simp only [zonk_row, pureBind] at z
    obtain ⟨_, _, many, done⟩ := splitRun z
    cases done
    obtain ⟨rfl, _, mid, eq⟩ := zonked v ls many
    simp only [row_sorted, pureBind] at sort
    obtain ⟨_, _, sorted, endStep⟩ := splitRun sort
    cases endStep
    cases m with
    | zero => cases sorted
    | succ =>
      simp only [sort_labels, pureBind] at sorted
      obtain ⟨rfl, _, out, _, ev⟩ := sortedFold mid .nil (by simp [Ordered]) sorted
      refine ⟨rfl, _, _, rfl, out, ?_⟩
      intro τ e q
      rw [ev, eq τ e]; rfl

-- Reconciliation of closed tails rejects every nonempty remainder.
theorem noExtras (h : Done s (reconcile_tails m (.Row xs .TailClosed)
    (.Row ys .TailClosed) l r) t ()) : t = s ∧ l = [] ∧ r = [] := by
  cases m with
  | zero => cases h
  | succ m =>
    simp only [reconcile_tails, pureBind] at h
    cases m with
    | zero => cases h
    | succ m =>
      cases l <;> cases r <;> simp only [require_no_extras, pureBind] at h
      · cases h; exact ⟨rfl,rfl,rfl⟩
      all_goals
        cases m with
        | zero => cases h
        | succ k =>
          rw [row_mismatch] at h
          obtain ⟨_, ⟨_, _⟩, _, fail⟩ := splitRun h
          cases k <;> cases fail

inductive Pairs (n : Nat) : List (Label × Label) → Payloads → Payloads → Prop where
  | nil : Pairs n [] [] []
  | cons : Items (In n) xs ts → Items (In n) ys us → Pairs n ps as bs →
      Pairs n ((.Label key xs, .Label key ys) :: ps) ((key, ts) :: as) ((key, us) :: bs)

theorem paired (ls : Labels n xs as) (rs : Labels n ys bs)
    (h : Done s (@split_common Sol m xs ys) t (ps, [], [])) :
    t = s ∧ Pairs n ps as bs := by
  induction m generalizing xs as ys bs t ps with
  | zero => cases h
  | succ m ih =>
    cases ls <;> cases rs <;> simp only [split_common, pureBind] at h
    · cases h; exact ⟨rfl, .nil⟩
    · cases h
    · cases h
    · rename_i key a left _ _ _ _ key' b right
      split at h
      · rename_i e
        have eq := eq_of_beq e
        subst key'
        obtain ⟨_, ⟨_, _, _⟩, loop, done⟩ := splitRun h
        cases done
        obtain ⟨rfl, rest⟩ := ih left right loop
        exact ⟨rfl, .cons a b rest⟩
      · repeat' first | split at h | (obtain ⟨_, ⟨_, _, _⟩, _, done⟩ := splitRun h; cases done)

theorem payloads (v : Valid n s σ) (pairs : Pairs n ps as bs)
    (h : Done s (unify_label_args m ps) t ()) :
    ∃ τ, Valid n t τ ∧ Extends σ τ ∧ ∀ q, view τ q as = view τ q bs := by
  induction m generalizing s σ ps as bs with
  | zero => cases h
  | succ m ih =>
    cases pairs with
    | nil => cases h; exact ⟨_, v, Extends.refl, by intros; rfl⟩
    | cons lhs rhs rest =>
      simp only [unify_label_args, pureBind] at h
      obtain ⟨_, _, args, more⟩ := splitRun h
      obtain ⟨_, mid, e, eq⟩ := (together n m).2 _ _ v lhs rhs args
      obtain ⟨_, vt, e', eq'⟩ := ih mid rest more
      exact ⟨_, vt, Extends.trans e e', fun q => by
        simp only [view, mapExtend e' lhs rhs eq, eq']⟩

theorem closed_sound (v : Valid n s σ) (ls : Labels n xs as) (rs : Labels n ys bs)
    (h : Done s (unify_row m (.Row xs .TailClosed) (.Row ys .TailClosed)) t ()) :
    ∃ τ, Valid n t τ ∧ Extends σ τ ∧ ∀ q, view τ q as = view τ q bs := by
  cases m with
  | zero => cases h
  | succ m =>
    rw [unify_row] at h
    obtain ⟨_, _, x, more⟩ := splitRun h
    obtain ⟨rfl, _, _, rfl, left, el⟩ := prepared v ls x
    obtain ⟨_, _, y, afterY⟩ := splitRun more
    obtain ⟨rfl, _, _, rfl, right, er⟩ := prepared v rs y
    simp only [pureBind] at afterY
    obtain ⟨_, ⟨ps, l, r⟩, split, afterSplit⟩ := splitRun afterY
    obtain ⟨_, _, args, last⟩ := splitRun afterSplit
    cases m with
    | zero => cases args
    | succ m =>
      cases ps <;> simp only [PrismExtract.Data.List.is_nil, solved_tail, pureBind,
        Bool.false_eq_true, ↓reduceIte] at last
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := noExtras last
        obtain ⟨rfl, pairs⟩ := paired left right split
        obtain ⟨τ, vt, e, eq⟩ := payloads v pairs args
        exact ⟨τ, vt, e, fun q => (el τ e q).symm.trans ((eq q).trans (er τ e q))⟩

end ClosedRows
