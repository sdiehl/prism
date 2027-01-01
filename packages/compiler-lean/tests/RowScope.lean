import ClosedRows
import RequestScope

open PrismExtract Prism.Tc Forest Unification Handler
open PrismExtract.Solve hiding Subst Row

namespace ClosedRows

variable {n m k policy : Nat} {s t : Heap} {σ : Subst}

theorem zonkScoped (v : Valid n s σ) (ls : Labels n xs as) :
    Scoped n policy s (zonk_labels m xs) := by
  induction m generalizing xs as with
  | zero => exact .stop
  | succ m ih =>
    cases ls with
    | nil => exact .ok
    | cons a rest =>
      simp only [zonk_labels, pureBind]
      apply Scoped.bind
      · exact ((zonks v m).2 a).bind fun _ _ _ => .ok
      intro t l h
      obtain ⟨_,_,z,ok⟩ := splitRun h
      cases ok
      obtain ⟨rfl,_⟩ := (normal v m).2 a z
      exact (ih rest).bind fun _ _ _ => .ok

theorem insertScoped (x : Label) (ys : List Label) :
    Scoped n policy s (insert_label m x ys) := by
  cases x
  induction m generalizing ys with
  | zero => exact .stop
  | succ m ih =>
    cases ys with
    | nil => exact .ok
    | cons y ys =>
      cases y
      cases m with
      | zero => exact .stop
      | succ m =>
        rw [insert_label]
        simp only [label_lt, pureBind]
        repeat' first | exact .ok | exact (ih ys).bind fun _ _ _ => .ok | split

theorem sortScoped (xs ys : List Label) :
    Scoped n policy s (PrismExtract.Data.List.foldl m
      (fun acc l => insert_label k l acc) ys xs) := by
  induction m generalizing xs ys s with
  | zero => exact .stop
  | succ m ih =>
    cases xs with
    | nil => exact .ok
    | cons l rest =>
      rw [PrismExtract.Data.List.foldl]
      exact (insertScoped l ys).bind fun _ acc _ => ih rest acc

theorem prepareScoped (v : Valid n s σ) (ls : Labels n xs as) :
    Scoped n policy s ((zonk_row m (.Row xs .TailClosed)).bind (row_sorted m)) := by
  cases m with
  | zero => exact .stop
  | succ k =>
    apply Scoped.bind
    · simp only [zonk_row, pureBind]
      exact (zonkScoped v ls).bind fun _ _ _ => .ok
    intro t r h
    simp only [zonk_row, pureBind] at h
    obtain ⟨_,_,_,ok⟩ := splitRun h
    cases ok
    simp only [row_sorted, pureBind]
    cases k with
    | zero => exact .stop
    | succ =>
      simp only [sort_labels, pureBind]
      exact (sortScoped _ _).bind fun _ _ _ => .ok

-- Even if unmatched labels remain, every paired payload must be
-- well scoped. Reconciliation occurs only after payload unification.
theorem splitScoped (ls : Labels n xs as) (rs : Labels n ys bs) :
    Scoped n policy s (split_common m xs ys) ∧
    ∀ {ps l r t}, Done s (split_common m xs ys) t (ps,l,r) →
      t = s ∧ ∃ left right, Pairs n ps left right := by
  induction m generalizing xs ys as bs with
  | zero => exact ⟨.stop, by intros; rename_i h; cases h⟩
  | succ k ih =>
    have lx := ls
    have ry := rs
    cases ls <;> cases rs <;> simp only [split_common, pureBind]
    all_goals try exact ⟨.ok, by intros; rename_i h; cases h; exact ⟨rfl,_,_,.nil⟩⟩
    rename_i key a left _ _ _ _ key' b right
    split
    · rename_i eq
      have same := eq_of_beq eq
      subst key'
      obtain ⟨scope,shape⟩ := ih left right
      refine ⟨scope.bind (by rintro _ ⟨_,_,_⟩ _; exact .ok), ?_⟩
      intro ps l r t run
      obtain ⟨_,⟨_,_,_⟩,step,done⟩ := splitRun run
      cases done
      obtain ⟨rfl,_,_,tail⟩ := shape step
      exact ⟨rfl,_,_,.cons a b tail⟩
    · split
      · obtain ⟨scope,shape⟩ := ih left ry
        refine ⟨scope.bind (by rintro _ ⟨_,_,_⟩ _; exact .ok), ?_⟩
        intro ps l r t run
        obtain ⟨_,⟨_,_,_⟩,step,done⟩ := splitRun run
        cases done
        exact shape step
      · obtain ⟨scope,shape⟩ := ih lx right
        refine ⟨scope.bind (by rintro _ ⟨_,_,_⟩ _; exact .ok), ?_⟩
        intro ps l r t run
        obtain ⟨_,⟨_,_,_⟩,step,done⟩ := splitRun run
        cases done
        exact shape step

theorem argsScoped (v : Valid n s σ) (pairs : Pairs n ps as bs) :
    Scoped n policy s (unify_label_args m ps) := by
  induction m generalizing s σ ps as bs with
  | zero => exact .stop
  | succ k ih =>
    cases pairs with
    | nil => exact .ok
    | cons a b rest =>
      simp only [unify_label_args, pureBind]
      apply ((scopedInputs n policy k).2 _ _ v a b).bind
      rintro t ⟨⟩ run
      obtain ⟨_,vt,_,_⟩ := (together n k).2 _ _ v a b run
      exact ih vt rest

theorem finishScoped : Scoped n policy s (reconcile_tails m (.Row xs .TailClosed)
    (.Row ys .TailClosed) l r) := by
  cases m with
  | zero => exact .stop
  | succ m =>
    simp only [reconcile_tails, pureBind]
    cases m with
    | zero => exact .stop
    | succ m =>
      cases l <;> cases r <;> simp only [require_no_extras, pureBind]
      · exact .ok
      all_goals
        cases m with
        | zero => exact .stop
        | succ k =>
          rw [row_mismatch]
          apply Scoped.dead
          apply branches
          rintro ⟨_,_⟩
          cases k <;> trivial

theorem rowsScoped (v : Valid n s σ) (ls : Labels n xs as) (rs : Labels n ys bs) :
    Scoped n policy s (unify_row m (.Row xs .TailClosed) (.Row ys .TailClosed)) := by
  cases m with
  | zero => exact .stop
  | succ m =>
    rw [unify_row]
    apply (prepareScoped v ls).bind
    intro t x h
    obtain ⟨rfl,_,_,rfl,left,_⟩ := prepared v ls h
    apply (prepareScoped v rs).bind
    intro t y h
    obtain ⟨rfl,_,_,rfl,right,_⟩ := prepared v rs h
    simp only [pureBind]
    apply (splitScoped (m := m) left right).1.bind
    rintro t ⟨ps,l,r⟩ split
    obtain ⟨rfl,_,_,pairs⟩ := (splitScoped (policy := policy) left right).2 split
    apply (argsScoped v pairs).bind
    intro u a _
    cases m with
    | zero => exact .stop
    | succ m =>
      cases ps <;> simp only [PrismExtract.Data.List.is_nil, solved_tail, pureBind,
        Bool.false_eq_true, ↓reduceIte] <;> exact finishScoped

-- Apply the closed-row result to the production handler with a fresh
-- allocation prefix. No pre-sortedness or uniqueness premise on labels.
theorem production_rows (ls : Labels n xs as) (rs : Labels n ys bs)
    (ok : PrismExtract.Control.Solve.eval_solve k (merge_sol policy)
      (fun _ => Handler.allocate n (unify_row m (.Row xs .TailClosed) (.Row ys .TailClosed))) =
        .ok ()) :
    ∃ t τ, Valid n t τ ∧ ∀ q, view τ q as = view τ q bs := by
  obtain ⟨_, path⟩ := Handler.eval_refines (rowsScoped (fresh n) ls rs) ok
  obtain ⟨_, v, _, eq⟩ := closed_sound (fresh n) ls rs path
  exact ⟨_, _, v, eq⟩

end ClosedRows
