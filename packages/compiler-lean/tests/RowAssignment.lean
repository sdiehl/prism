import RowSplit

open PrismExtract Prism.Tc Forest Unification Handler ClosedRows
open PrismExtract.Solve hiding Subst Row

namespace OpenRows

variable {s t : Heap} {n m k : Nat} {σ : Subst}

abbrev TailFree (n : Nat) (s : Heap) := s n = .root .RowUnsolved

theorem readTail (free : TailFree n s) {next : Option (Int × Sol) → Run α}
    (rest : Rule (n+1) s (next (some (↑n,.RowUnsolved))) P) :
    Rule (n+1) s (.op1 ↑n next) P := by
  constructor
  · exact fun _ => .read (by omega) (.here free) (rest.safe _)
  · intro t x run
    cases run with
    | read p done =>
      obtain ⟨rfl,rfl⟩ := p.unique (.here free)
      exact rest.result _ _ done

theorem zonkedLabels (v : Valid n s σ) (ls : Labels n xs as) :
    Rule (n+1) s (zonk_labels m xs) (fun t ys =>
      t = s ∧ ∃ bs, Labels n ys bs ∧ ∀ τ, Extends σ τ → ∀ q, view τ q bs = view τ q as) :=
  ⟨fun _ => widen (zonkScoped v ls), fun _ _ h => zonked v ls h⟩

theorem sortedLabels (ls : Labels n xs as) :
    Rule (n+1) s (@sort_labels Sol m xs)
      (fun t ys => t = s ∧ ∃ bs, Labels n ys bs ∧ Ordered bs ∧
        ∀ τ q, view τ q bs = view τ q as) := by
  cases m with
  | zero => exact .stop
  | succ m =>
    simp only [sort_labels,pureBind]
    exact ⟨fun _ => sortScoped _ _, fun _ _ h => sortedFold ls .nil (by simp [Ordered]) h⟩

inductive EndAt (n : Nat) : Tail → Prop where
  | closed : EndAt n .TailClosed
  | openEnd : EndAt n (.TailMeta ↑n)

theorem prepare (v : Valid n s σ) (free : TailFree n s)
    (ls : Labels n xs as) (tail : EndAt n u) :
    Rule (n+1) s ((zonk_row m (.Row xs u)).bind (row_sorted m))
      (fun t r => t = s ∧ ∃ ys bs, r = .Row ys u ∧ Labels n ys bs ∧ Ordered bs ∧
        ∀ τ, Extends σ τ → ∀ q, view τ q bs = view τ q as) := by
  cases m with
  | zero => exact .stop
  | succ m =>
    have z : Rule (n+1) s (zonk_row (m+1) (.Row xs u))
        (fun t r => t = s ∧ ∃ ys bs, r = .Row ys u ∧ Labels n ys bs ∧
          ∀ τ, Extends σ τ → ∀ q, view τ q bs = view τ q as) := by
      cases tail
      · exact (zonkedLabels v ls).bind fun _ _ ⟨e,_,h,eq⟩ => .ret ⟨e,_,_,rfl,h,eq⟩
      · apply readTail free
        exact (zonkedLabels v ls).bind fun _ _ ⟨e,_,h,eq⟩ => .ret ⟨e,_,_,rfl,h,eq⟩
    apply z.bind
    rintro t r ⟨rfl,ys,_,rfl,mid,eq⟩
    simp only [row_sorted,pureBind]
    apply (sortedLabels mid).bind
    rintro _ _ ⟨e,_,out,ord,ev⟩
    exact .ret ⟨e,_,_,rfl,out,ord,fun τ ext q => (ev τ q).trans (eq τ ext q)⟩

theorem occurs (v : Valid n s σ) (free : TailFree n s) (ls : Labels n xs as) :
    Rule (n+1) s (row_occurs m n (.Row xs .TailClosed)) (fun t _ => t = s) := by
  cases m with
  | zero => exact .stop
  | succ k =>
    rw [row_occurs]
    refine Rule.bind (P := fun t _ => t = s) ?_ ?_
    · cases k with
      | zero => exact .stop
      | succ j =>
        simp only [zonk_row,pureBind]
        refine Rule.bind (P := fun t r => t = s ∧ ∃ ys bs, r = .Row ys .TailClosed ∧ Labels n ys bs)
          ?_ ?_
        · exact (zonkedLabels v ls).bind fun _ _ ⟨e,_,h,_⟩ => .ret ⟨e,_,_,rfl,h⟩
        · rintro _ _ ⟨rfl,_,_,rfl,h⟩
          exact Rule.quiet (RowCollector.free _ h)
    · rintro _ ids rfl
      cases k with
      | zero => exact .stop
      | succ => apply readTail free; exact Rule.quiet (RowCollector.elem _ _ _)

def assigned (s : Heap) (n : Nat) (xs : List Label) :=
  write s n (.root (.RowSolved (.Row xs .TailClosed)))

theorem assignTail (v : Valid n s σ) (free : TailFree n s) (ls : Labels n xs as) :
    Rule (n+1) s (solve_row_tail m n xs .TailClosed) (fun t _ => t = assigned s n xs) := by
  cases m with
  | zero => exact .stop
  | succ k =>
    simp only [solve_row_tail,pureBind]
    apply (occurs v free ls).bind
    rintro _ flag rfl
    cases flag with
    | true =>
      apply Rule.dead
      apply branches
      intro
      cases k <;> trivial
    | false =>
      constructor
      · exact fun _ => .set (by omega) (.here free) rfl .ok
      · intro t x h
        cases h with
        | set path done =>
          obtain ⟨rfl,rfl⟩ := path.unique (.here free)
          cases done; rfl

end OpenRows
