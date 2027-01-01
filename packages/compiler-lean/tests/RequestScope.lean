import HandlerProof

open PrismExtract PrismExtract.Control.Solve Prism.Tc Forest Unification
open PrismExtract.Solve hiding Subst

namespace Handler

variable {n m i : Nat} {s : Heap} {σ : Subst}

-- After a returning request the continuation can use all the facts
-- already proved about successful abstract runs, including heap updates.
theorem Scoped.bind {p : Run α} {f : α → Run β} (safe : Scoped n m s p)
    (next : ∀ t x, Done s p t x → Scoped n m t (f x)) :
    Scoped n m s (p.bind f) := by
  induction safe with
  | dead h => exact .dead (through h (fun _ e => False.elim e))
  | ok => exact next _ _ .ok
  | stop => exact .stop
  | abort => exact .abort
  | read hi path _ ih =>
    exact .read hi path (ih fun _ _ step => next _ _ (.read path step))
  | set hi path sort _ ih =>
    exact .set hi path sort (ih fun _ _ step => next _ _ (.set path step))
  | same hi hj a b _ ih =>
    exact .same hi hj a b (ih fun _ _ step => next _ _ (.same a b step))
  | union hi hj a b ne sort _ ih =>
    exact .union hi hj a b ne sort fun v hv =>
      ih v hv fun _ _ step => next _ _ (.union a b ne hv step)

theorem heads (v : Valid n s σ) (hx : Shape (In n) x a) (fuel : Nat) :
    Scoped n m s (zonk_head fuel x) := by
  induction fuel generalizing x a with
  | zero => exact .stop
  | succ k ih =>
    cases hx with
    | hole i hi =>
      obtain ⟨r,d,path,_,ans⟩ := v.live i hi
      refine .read hi path ?_
      cases d with
      | TyUnsolved => exact .ok
      | TySolved =>
        obtain ⟨_,h,_⟩ := ans
        exact ih h
      | _ => contradiction
    | _ => exact .ok

theorem zonks (v : Valid n s σ) (fuel : Nat) :
    (∀ {x a}, Shape (In n) x a → Scoped n m s (zonk_v fuel x)) ∧
    (∀ {xs ts}, Items (In n) xs ts → Scoped n m s (zonk_each fuel xs)) := by
  induction fuel with
  | zero => exact ⟨fun _ => .stop, fun _ => .stop⟩
  | succ k ih =>
    constructor
    · intro x a hx
      cases hx with
      | hole i hi =>
        obtain ⟨r,d,path,_,ans⟩ := v.live i hi
        refine .read hi path ?_
        cases d with
        | TyUnsolved => exact .ok
        | TySolved =>
          obtain ⟨_,h,_⟩ := ans
          exact ih.1 h
        | _ => contradiction
      | tuple hs => exact (ih.2 hs).bind fun _ _ _ => .ok
      | con hs =>
        cases hs with
        | nil => exact .ok
        | cons a b => exact (ih.2 (.cons a b)).bind fun _ _ _ => .ok
      | _ => exact .ok
    · intro xs ts hs
      cases hs with
      | nil => exact .ok
      | cons a b =>
        rw [zonk_each]
        apply (ih.1 a).bind
        intro t y run
        obtain ⟨rfl,_⟩ := (normal v k).1 a run
        exact (ih.2 b).bind fun _ _ _ => .ok

theorem checks (fuel : Nat) :
    (∀ {x a}, Shape (In n) x a → Scoped n m s (@occurs_v Sol fuel i x)) ∧
    (∀ {xs ts}, Items (In n) xs ts → Scoped n m s (@occurs_each Sol fuel i xs)) := by
  induction fuel with
  | zero => exact ⟨fun _ => .stop, fun _ => .stop⟩
  | succ k ih =>
    constructor
    · intro x a h
      cases h with
      | tuple hs | con hs => exact ih.2 hs
      | _ => exact .ok
    · intro xs ts h
      cases h with
      | nil => exact .ok
      | cons a b =>
        rw [occurs_each]
        apply (ih.1 a).bind
        intro t flag run
        cases flag with
        | true => exact .ok
        | false =>
          have eq : t = s := (Unification.absent i k _).1 a run |>.1
          subst t
          exact ih.2 b

theorem assignment (v : Valid n s σ) (hi : Free n s i) (hx : Shape (In n) x a)
    (fuel : Nat) : Scoped n m s ((zonk_v fuel x).bind (solve_ty fuel i)) := by
  apply ((zonks v fuel).1 hx).bind
  intro t y z
  obtain ⟨rfl,hy⟩ := (normal v fuel).1 hx z
  cases fuel with
  | zero => exact .stop
  | succ k =>
    rw [solve_ty]
    have h := hy.weaken (Q := In n) (fun _ e => e.1)
    apply ((checks (i := i) k).1 h).bind
    intro u flag test
    cases flag with
    | true =>
      apply Scoped.dead
      apply branches
      intro err
      cases k <;> trivial
    | false =>
      obtain ⟨rfl,_⟩ := (Unification.absent i k _).1 h test
      exact .set hi.1 (.here hi.2) rfl .ok

theorem mismatchStops : Scoped n m s (mismatch fuel x y) := by
  cases fuel with
  | zero => exact .stop
  | succ k =>
    rw [mismatch]
    apply Scoped.dead
    apply branches
    rintro ⟨_,_⟩
    cases k <;> trivial

theorem linking (hi : Free n s i) (hj : Free n s j) :
    Scoped n m s (.op3 ↑i ↑j «#Run».ok) := by
  by_cases e : i = j
  · subst j
    exact .same hi.1 hi.1 (.here hi.2) (.here hi.2) .ok
  · exact .union hi.1 hj.1 (.here hi.2) (.here hj.2) e rfl fun _ _ => .ok

set_option maxHeartbeats 3000000 in
theorem scopedInputs (n m fuel : Nat) :
    (∀ {s σ x y a b}, Valid n s σ → Shape (In n) x a → Shape (In n) y b →
      Scoped n m s (unify_v fuel x y)) ∧
    (∀ {s σ xs ys as bs} (x y : VTy), Valid n s σ →
      Items (In n) xs as → Items (In n) ys bs →
      Scoped n m s (unify_each fuel x y xs ys)) := by
  induction fuel with
  | zero => constructor <;> intros <;> exact .stop
  | succ k ih =>
    obtain ⟨ty,many⟩ := ih
    constructor
    · intro s σ x y a b v hx hy
      rw [unify_v]
      apply (heads v hx k).bind
      intro t x' left
      obtain ⟨rfl,rx,_,ha,_⟩ := headResult v k hx left
      apply (heads v hy k).bind
      intro t y' right
      obtain ⟨rfl,ry,_,hb,_⟩ := headResult v k hy right
      have xa := ha
      have yb := hb
      cases ha <;> cases hb <;> simp only [pureBind]
      all_goals first
        | exact .ok
        | exact mismatchStops
        | exact assignment v (Ready.free rx) yb k
        | exact assignment v (Ready.free ry) xa k
        | skip
      · split
        · exact .ok
        · exact linking (Ready.free rx) (Ready.free ry)
      · exact many _ _ v (by assumption) (by assumption)
      · split
        · exact many _ _ v (by assumption) (by assumption)
        · exact mismatchStops
    · intro s σ xs ys as bs x y v ha hb
      cases ha <;> cases hb <;> rw [unify_each, pureBind]
      · exact .ok
      · exact mismatchStops
      · exact mismatchStops
      · rename_i ax axs _ _ _ _ by' bys
        apply (ty v ax by').bind
        intro t u run
        cases u
        obtain ⟨_,vt,_,_⟩ := unify_sound v ax by' k run
        exact many _ _ vt axs bys

theorem production_unify (hx : Shape (In n) x a) (hy : Shape (In n) y b)
    (ok : eval_solve k (merge_sol m) (fun _ => allocate n (unify_v fuel x y)) = .ok ()) :
    ∃ t σ, Valid n t σ ∧ applyTy σ a = applyTy σ b := by
  obtain ⟨_,path⟩ := eval_refines ((scopedInputs n m fuel).1 (fresh n) hx hy) ok
  obtain ⟨_,v,_,eq⟩ := unify_sound (fresh n) hx hy fuel path
  exact ⟨_,_,v,eq⟩

private def probe := unify_v 16 (.VTuple [.VMeta 0, .VMeta 1]) (.VTuple [.VMeta 1, .VInt])

example : Scoped 2 16 blank probe :=
  (scopedInputs 2 16 16).1 (fresh 2)
    (.tuple (.cons (.hole 0 (by decide)) (.cons (.hole 1 (by decide)) .nil)))
    (.tuple (.cons (.hole 1 (by decide)) (.cons .int .nil)))

example : eval_solve 16 (merge_sol 16) (fun _ => allocate 2 probe) = .ok () := by rfl

end Handler
