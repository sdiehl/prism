import RowFrame

open PrismExtract Prism.Tc Forest Unification Handler ClosedRows
open PrismExtract.Solve hiding Subst Row

namespace OpenRows

variable {s t : Heap} {n m : Nat} {σ : Subst}

-- Appending a residual preserves the order of repeated labels. At an
-- unmatched head, the opposite sorted list has no such label left.
theorem earlier (lt : key < key') (ord : Ordered ((key',ts)::xs)) (τ : Subst) :
    view τ key ((key',ts)::xs) = [] := by
  apply missing
  intro p hp eq
  have no := (List.pairwise_cons.mp ord).1
  rcases List.mem_cons.mp hp with rfl | mem
  · exact (Std.ne_of_lt lt) eq
  · exact no p mem (by rw [← eq]; exact lt)

def Balanced (as bs ls rs a b : Payloads) :=
  ∀ τ q, view τ q a = view τ q b →
    view τ q as ++ view τ q rs = view τ q bs ++ view τ q ls

theorem Balanced.flip (h : Balanced as bs ls rs a b) : Balanced bs as rs ls b a :=
  fun τ q eq => (h τ q eq.symm).symm

theorem Balanced.extra (h : Balanced as bs ls rs a b) (none : ∀ τ, view τ key bs = []) :
    Balanced ((key,ts)::as) bs ((key,ts)::ls) rs a b := by
  intro τ q eq
  have step := h τ q eq
  by_cases same : q = key
  · subst q
    rw [none] at step
    simp only [view, ↓reduceIte, List.cons_append, none, List.nil_append] at *
    exact congrArg _ step
  · simpa only [view, ite_eq_right same] using step

theorem Balanced.pair (h : Balanced as bs ls rs a b) :
    Balanced ((key,ts)::as) ((key,us)::bs) ls rs ((key,ts)::a) ((key,us)::b) := by
  intro τ q eq
  by_cases same : q = key
  · subst q
    simp only [view, ↓reduceIte, List.cons.injEq, List.cons_append] at eq ⊢
    exact ⟨eq.1,h _ _ eq.2⟩
  · simp only [view, ite_eq_right same] at eq ⊢
    exact h _ _ eq

theorem splitResult (ls : Labels n xs as) (rs : Labels n ys bs)
    (lo : Ordered as) (ro : Ordered bs)
    (run : Done s (@split_common Sol m xs ys) t (ps,l,r)) :
    t = s ∧ ∃ a b left right, Pairs n ps a b ∧ Labels n l left ∧ Labels n r right ∧
      Balanced as bs left right a b := by
  induction m generalizing xs ys as bs t ps l r with
  | zero => cases run
  | succ m ih =>
    have lx := ls
    have ry := rs
    cases ls <;> cases rs <;> simp only [split_common,pureBind] at run
    all_goals try
      cases run
      exact ⟨rfl,[],[],_,_,.nil,lx,ry,by intros τ q _; simp [view]⟩
    rename_i key a left _ _ _ _ key' b right
    have ll := (List.pairwise_cons.mp lo).2
    have rr := (List.pairwise_cons.mp ro).2
    split at run
    · rename_i e
      have eq := eq_of_beq e
      subst key'
      obtain ⟨_,⟨_,_,_⟩,loop,done⟩ := splitRun run
      cases done
      obtain ⟨rfl,_,_,_,_,pairs,u,v,h⟩ := ih left right ll rr loop
      exact ⟨rfl,_,_,_,_,.cons a b pairs,u,v,h.pair⟩
    · rename_i ne
      by_cases lt : key < key'
      · simp [lt] at run
        obtain ⟨_,⟨_,_,_⟩,loop,done⟩ := splitRun run
        cases done
        obtain ⟨rfl,_,_,_,_,pairs,u,v,h⟩ := ih left ry ll ro loop
        exact ⟨rfl,_,_,_,_,pairs,.cons a u,v,h.extra (earlier lt ro)⟩
      · have gt : key' < key := by
          rcases Std.lt_trichotomy key key' with l | e | g
          · contradiction
          · subst key'; simp at ne
          · exact g
        simp [lt] at run
        obtain ⟨_,⟨_,_,_⟩,loop,done⟩ := splitRun run
        cases done
        obtain ⟨rfl,_,_,_,_,pairs,u,v,h⟩ := ih lx right lo rr loop
        exact ⟨rfl,_,_,_,_,pairs,u,.cons b v,(h.flip.extra (earlier gt lo)).flip⟩

end OpenRows
