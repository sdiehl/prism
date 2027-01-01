import RowAssignment

open PrismExtract Prism.Tc Forest Unification Handler ClosedRows
open PrismExtract.Solve hiding Subst Row

namespace OpenRows

variable {s t : Heap} {n m k : Nat} {σ : Subst}

-- Exactly one side starts with a flexible tail, in either orientation.
inductive Ends (n : Nat) : Tail → Tail → Prop where
  | left : Ends n (.TailMeta ↑n) .TailClosed
  | right : Ends n .TailClosed (.TailMeta ↑n)

def suffix (u : Tail) (rest : List α) := match u with
  | .TailMeta _ => rest
  | _ => []

def Solved (n : Nat) (σ : Subst) (u v : Tail) (as bs : Payloads) (t : Heap) :=
  ∃ mid τ xs cs, Valid n mid τ ∧ TailFree n mid ∧ Extends σ τ ∧
    t = assigned mid n xs ∧ Labels n xs cs ∧
    ∀ q, view τ q as ++ suffix u (view τ q cs) = view τ q bs ++ suffix v (view τ q cs)

theorem mismatch : Rule k s (@row_mismatch α Sol m x y) P := by
  cases m with
  | zero => exact .stop
  | succ k =>
    rw [row_mismatch]
    apply Rule.dead
    apply branches
    rintro ⟨_,_⟩
    cases k <;> trivial

theorem reconcile (ends : Ends n u v) (valid : Valid n s τ) (free : TailFree n s)
    (ext : Extends σ τ) (left : Labels n l ls) (right : Labels n r rs)
    (balanced : ∀ q, view τ q as ++ view τ q rs = view τ q bs ++ view τ q ls) :
    Rule (n+1) s (reconcile_tails m (.Row xs u) (.Row ys v) l r)
      (fun t _ => Solved n σ u v as bs t) := by
  match m with
  | 0 => exact .stop
  | 1 => cases ends <;> exact .stop
  | k+2 =>
    cases ends with
    | left =>
      cases left with
      | nil =>
        have step := assignTail (m := k+1) valid free right
        exact ⟨step.safe,fun _ _ h => ⟨_,_,_,_,valid,free,ext,step.result _ _ h,right,balanced⟩⟩
      | cons =>
        simp only [reconcile_tails,Data.List.is_nil,pureBind,Bool.false_eq_true,↓reduceIte]
        exact mismatch
    | right =>
      cases right with
      | nil =>
        have step := assignTail (m := k+1) valid free left
        exact ⟨step.safe,fun _ _ h => ⟨_,_,_,_,valid,free,ext,step.result _ _ h,left,balanced⟩⟩
      | cons =>
        simp only [reconcile_tails,Data.List.is_nil,pureBind,Bool.false_eq_true,↓reduceIte]
        exact mismatch


theorem record {p : Run α} (h : ∀ m, Scoped n m s p) :
    Rule (n+1) s p (fun t a => Done s p t a) :=
  ⟨fun m => widen (h m), fun _ _ e => e⟩

theorem openSound (ends : Ends n u v) (valid : Valid n s σ) (free : TailFree n s)
    (links : Bounded n s) (ls : Labels n xs as) (rs : Labels n ys bs) :
    Rule (n+1) s (unify_row m (.Row xs u) (.Row ys v))
      (fun t _ => Solved n σ u v as bs t) := by
  cases m with
  | zero => exact .stop
  | succ k =>
    rw [unify_row]
    apply (prepare valid free ls (show EndAt n u by cases ends <;> constructor)).bind
    rintro _ _ ⟨rfl,lx,_,rfl,left,lo,el⟩
    apply (prepare valid free rs (show EndAt n v by cases ends <;> constructor)).bind
    rintro _ _ ⟨rfl,ry,_,rfl,right,ro,er⟩
    simp only [pureBind]
    apply (record (p := split_common k lx ry) (fun _ => (splitScoped left right).1)).bind
    rintro _ ⟨ps,l,r⟩ split
    obtain ⟨rfl,_,_,_,_,pairs,hl,hr,eq⟩ := splitResult left right lo ro split
    apply (record (p := unify_label_args k ps) (fun _ => argsScoped valid pairs)).bind
    rintro t ⟨⟩ args
    obtain ⟨τ,vt,e,matched⟩ := payloads valid pairs args
    have still : TailFree n t := (frame (argsScoped valid pairs) links args).trans free
    have balance := fun q => eq τ q (matched q)
    simp only [el τ e,er τ e] at balance
    cases k with
    | zero => exact .stop
    | succ k =>
      cases ps <;> cases ends <;>
        simp only [Data.List.is_nil,solved_tail,pureBind,Bool.false_eq_true,↓reduceIte]
      all_goals try apply readTail still
      all_goals first
        | exact reconcile (m := k+1) (xs := lx) (ys := ry) .left vt still e hl hr balance
        | exact reconcile (m := k+1) (xs := lx) (ys := ry) .right vt still e hl hr balance

end OpenRows
