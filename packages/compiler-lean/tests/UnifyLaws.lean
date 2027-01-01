import ForestLaws

open PrismExtract Prism.Tc
open PrismExtract.Solve hiding Subst
open Forest

namespace Unification

abbrev Run := «#Run» Sol

-- Interpret successful first-order requests using the parent links and
-- smaller-key union policy of Control.Solve.eval_solve. Invalid accesses,
-- aborts, exhaustion and fresh allocations have no successful derivation.
-- The fragment starts after allocation, with all ids below n.
def join (s : Heap) (i j : Nat) (d : Sol) : Heap :=
  write (write s (min i j) (.root d)) (max i j) (.parent (min i j))

inductive Done : Heap → Run α → Heap → α → Prop where
  | ok : Done s (.ok a) s a
  | read : Find s i r d → Done s (k (some (↑r, d))) t a → Done s (.op1 ↑i k) t a
  | set : Find s i r old → Done (write s r (.root d)) (k ()) t a → Done s (.op0 ↑i d k) t a
  | union : Find s i r d → Find s j u e → r ≠ u →
      (if r < u then @merge_sol Sol fuel d e else @merge_sol Sol fuel e d) = .ok v →
      Done (join s r u v) (k ()) t a → Done s (.op3 ↑i ↑j k) t a
  | same : Find s i r d → Find s j r d → Done s (k ()) t a → Done s (.op3 ↑i ↑j k) t a

variable {s t u : Heap} {n i j : Nat} {σ τ : Subst}

theorem splitRun {m : Run α} {f : α → Run β} {b : β} (h : Done s (m.bind f) t b) :
    ∃ u a, Done s m u a ∧ Done u (f a) t b := by
  induction m generalizing s with
  | ok a => exact ⟨s, a, .ok, h⟩
  | error | op2 | op4 | op5 | op6 => simp only [«#Run».bind, «#Run».fold] at h; cases h
  | op0 i d k ih =>
    simp only [«#Run».bind, «#Run».fold] at h
    cases h with
    | set p rest =>
      obtain ⟨_, _, go, more⟩ := ih _ rest
      exact ⟨_, _, .set p go, more⟩
  | op1 i k ih =>
    simp only [«#Run».bind, «#Run».fold] at h
    cases h with
    | read p rest =>
      obtain ⟨_, _, go, more⟩ := ih _ rest
      exact ⟨_, _, .read p go, more⟩
  | op3 i j k ih =>
    simp only [«#Run».bind, «#Run».fold] at h
    cases h with
    | union p q ne merge rest =>
      obtain ⟨_, _, go, more⟩ := ih _ rest
      exact ⟨_, _, .union p q ne merge go, more⟩
    | same p q rest =>
      obtain ⟨_, _, go, more⟩ := ih _ rest
      exact ⟨_, _, .same p q go, more⟩

theorem impossible {x y : VTy} (h : Done s (mismatch n x y) t ()) : False := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [mismatch] at h
    obtain ⟨_, ⟨_, _⟩, _, fail⟩ := splitRun h
    cases n <;> cases fail

-- A full zonk leaves only unsolved representatives. Unlike a head
-- lookup, this property extends to the children of every constructor.
theorem normal (v : Valid n s σ) (fuel : Nat) :
    (∀ {x a t y}, Shape (In n) x a → Done s (zonk_v fuel x) t y →
      t = s ∧ Shape (Free n s) y (applyTy σ a)) ∧
    (∀ {xs ts t ys}, Items (In n) xs ts → Done s (zonk_each fuel xs) t ys →
      t = s ∧ Items (Free n s) ys (ts.map (applyTy σ))) := by
  induction fuel with
  | zero => constructor <;> intros <;> rename_i h <;> cases h
  | succ m ih =>
    obtain ⟨ty, many⟩ := ih
    constructor
    · intro x a t y hx h
      cases hx with
      | hole i hi =>
        simp only [zonk_v, «#Run».bind, «#Run».fold] at h
        cases h with
        | read p rest =>
          obtain ⟨hr, ans⟩ := v.read hi p
          rename_i r d
          cases d with
          | TyUnsolved =>
            cases rest
            rw [show applyTy σ (.exist i) = .exist r from ans]
            exact ⟨rfl, .hole _ ⟨hr, p.root⟩⟩
          | TySolved z =>
            obtain ⟨a, ha, eq⟩ := ans
            rw [eq]
            exact ty ha rest
          | _ => contradiction
      | tuple hs =>
        rw [zonk_v] at h
        obtain ⟨_, _, hxs, done⟩ := splitRun h
        cases done
        obtain ⟨rfl, hys⟩ := many hs hxs
        simp only [applyTy]
        exact ⟨trivial, .tuple hys⟩
      | con hs =>
        simp only [applyTy]
        cases hs with
        | nil => cases h; exact ⟨rfl, .con .nil⟩
        | cons a b =>
          rw [zonk_v] at h
          obtain ⟨_, _, hxs, done⟩ := splitRun h
          cases done
          obtain ⟨rfl, hys⟩ := many (.cons a b) hxs
          exact ⟨rfl, .con hys⟩
      | _ => cases h; simp only [applyTy]; exact ⟨trivial, by constructor⟩
    · intro xs ts t ys hx h
      cases hx with
      | nil => cases h; exact ⟨rfl, .nil⟩
      | cons a b =>
        rw [zonk_each] at h
        obtain ⟨_, _, first, rest⟩ := splitRun h
        obtain ⟨rfl, ha⟩ := ty a first
        obtain ⟨_, _, more, done⟩ := splitRun rest
        obtain ⟨rfl, hb⟩ := many b more
        cases done
        exact ⟨rfl, .cons ha hb⟩

theorem absent (i fuel : Nat) (P : Nat → Prop) :
    (∀ {x a s t}, Shape P x a → Done s (@occurs_v Sol fuel i x) t false →
      t = s ∧ Shape (fun k => P k ∧ k ≠ i) x a) ∧
    (∀ {xs ts s t}, Items P xs ts → Done s (@occurs_each Sol fuel i xs) t false →
      t = s ∧ Items (fun k => P k ∧ k ≠ i) xs ts) := by
  induction fuel with
  | zero => constructor <;> intros <;> rename_i h <;> cases h
  | succ m ih =>
    obtain ⟨ty, many⟩ := ih
    constructor
    · intro x a s t hx h
      cases hx with
      | hole j hj =>
        simp only [occurs_v] at h
        by_cases e : i = j
        · subst j; simp at h; cases h
        · have no : ((i : Int) == (j : Int)) = false := by rw [beq_eq_false_iff_ne]; omega
          rw [no] at h
          cases h
          exact ⟨rfl, .hole j ⟨hj, Ne.symm e⟩⟩
      | tuple hs | con hs =>
        obtain ⟨rfl, hs⟩ := many hs h
        exact ⟨rfl, by constructor; exact hs⟩
      | _ => cases h; exact ⟨rfl, by constructor⟩
    · intro xs ts s t hx h
      cases hx with
      | nil => cases h; exact ⟨rfl, .nil⟩
      | cons a b =>
        rw [occurs_each] at h
        obtain ⟨_, flag, one, rest⟩ := splitRun h
        cases flag with
        | true => cases rest
        | false =>
          obtain ⟨rfl, ha⟩ := ty a one
          obtain ⟨rfl, hb⟩ := many b rest
          exact ⟨rfl, .cons ha hb⟩

def Ready (n : Nat) (s : Heap) : VTy → Prop
  | .VMeta k => ∃ i, k = (i : Nat) ∧ Free n s i
  | _ => True

theorem headResult (v : Valid n s σ) (fuel : Nat) (hx : Shape (In n) x a)
    (h : Done s (zonk_head fuel x) t y) :
    t = s ∧ Ready n s y ∧ ∃ b, Shape (In n) y b ∧ applyTy σ a = applyTy σ b := by
  induction fuel generalizing x a with
  | zero => cases h
  | succ m ih =>
    cases hx with
    | hole i hi =>
      simp only [zonk_head, «#Run».bind, «#Run».fold] at h
      cases h with
      | read p rest =>
        obtain ⟨hr, ans⟩ := v.read hi p
        rename_i r d
        cases d with
        | TyUnsolved =>
          cases rest
          exact ⟨rfl, ⟨r, rfl, hr, p.root⟩, _, .hole r hr, Eq.trans ans (v.fixed ⟨hr, p.root⟩).symm⟩
        | TySolved z =>
          obtain ⟨a, ha, eq⟩ := ans
          obtain ⟨e, ready, b, hb, eb⟩ := ih ha rest
          exact ⟨e, ready, b, hb, eq.trans eb⟩
        | _ => contradiction
    | tuple hs => cases h; exact ⟨rfl, trivial, _, .tuple hs, rfl⟩
    | con hs => cases h; exact ⟨rfl, trivial, _, .con hs, rfl⟩
    | _ => cases h; exact ⟨rfl, trivial, _, by constructor, rfl⟩

def Solves (n : Nat) (σ : Subst) (t : Heap) (a b : Ty) :=
  ∃ τ, Valid n t τ ∧ Extends σ τ ∧ applyTy τ a = applyTy τ b

theorem Solves.symm (h : Solves n σ t a b) : Solves n σ t b a := by
  obtain ⟨τ, v, e, eq⟩ := h
  exact ⟨τ, v, e, eq.symm⟩

theorem solve (v : Valid n s σ) (hi : Free n s i) (hx : Shape (In n) x a) (fuel : Nat)
    (h : Done s ((zonk_v fuel x).bind (solve_ty fuel i)) t ()) :
    Solves n σ t (.exist i) a := by
  obtain ⟨_, y, z, rest⟩ := splitRun h
  obtain ⟨rfl, hy⟩ := (normal v fuel).1 hx z
  cases fuel with
  | zero => cases rest
  | succ m =>
    rw [solve_ty] at rest
    obtain ⟨_, flag, check, step⟩ := splitRun rest
    cases flag with
    | true =>
      obtain ⟨_, _, _, fail⟩ := splitRun step
      cases m <;> cases fail
    | false =>
      obtain ⟨rfl, clean⟩ := (absent i m _).1 hy check
      cases step with
      | set p done =>
        cases done
        obtain ⟨rfl, rfl⟩ := (Find.here hi.2).unique p
        obtain ⟨τ, vt, e, eq⟩ := assign v hi clean
        have unchanged := hy.fixed (δ := σ) (fun _ f => v.fixed f)
        exact ⟨τ, vt, e, eq.trans (e (hy.weaken fun _ f => f.1) hx unchanged)⟩

theorem Ready.free (h : Ready n s (.VMeta ↑i)) : Free n s i := by
  obtain ⟨j, e, hj⟩ := h
  have : i = j := by omega
  exact this.symm ▸ hj

theorem unionRoots (v : Valid n s σ) (hi : Free n s i) (hj : Free n s j)
    (h : Done s (.op3 ↑i ↑j «#Run».ok) t ()) : Solves n σ t (.exist i) (.exist j) := by
  cases h with
  | same p q done =>
    cases done
    obtain ⟨rfl, _⟩ := (Find.here hi.2).unique p
    obtain ⟨rfl, _⟩ := (Find.here hj.2).unique q
    exact ⟨_, v, Extends.refl, rfl⟩
  | union p q ne merged done =>
    cases done
    obtain ⟨rfl, rfl⟩ := (Find.here hi.2).unique p
    obtain ⟨rfl, rfl⟩ := (Find.here hj.2).unique q
    rw [ite_self] at merged
    rename_i fuel value
    cases fuel with
    | zero => contradiction
    | succ =>
      cases merged
      have sameI : write s i (.root .TyUnsolved) = s := by
        funext k
        by_cases h : k = i <;> simp [write, h, hi.2]
      have sameJ : write s j (.root .TyUnsolved) = s := by
        funext k
        by_cases h : k = j <;> simp [write, h, hj.2]
      by_cases lt : i < j
      · simp only [join, Nat.min_eq_left (by omega : i ≤ j), Nat.max_eq_right (by omega : i ≤ j), sameI]
        exact Solves.symm (redirect v hj hi ne)
      · simp only [join, Nat.min_eq_right (by omega : j ≤ i), Nat.max_eq_left (by omega : j ≤ i), sameJ]
        exact redirect v hi hj (Ne.symm ne)

def Joint (n : Nat) (σ : Subst) (t : Heap) (as bs : List Ty) :=
  ∃ τ, Valid n t τ ∧ Extends σ τ ∧ as.map (applyTy τ) = bs.map (applyTy τ)

theorem pureBind (x : α) (k : α → Run β) :
    («#Run».ok x).bind k = k x := rfl

set_option maxHeartbeats 3000000 in
theorem together (n fuel : Nat) :
    (∀ {s σ t x y a b}, Valid n s σ → Shape (In n) x a → Shape (In n) y b →
      Done s (unify_v fuel x y) t () → Solves n σ t a b) ∧
    (∀ {s σ t xs ys as bs} (x y : VTy), Valid n s σ →
      Items (In n) xs as → Items (In n) ys bs →
      Done s (unify_each fuel x y xs ys) t () → Joint n σ t as bs) := by
  induction fuel with
  | zero => constructor <;> intros <;> rename_i h <;> cases h
  | succ m ih =>
    obtain ⟨ty, many⟩ := ih
    constructor
    · intro s σ t x y a b v hx hy h
      rw [unify_v] at h
      obtain ⟨_, x', left, rest⟩ := splitRun h
      obtain ⟨rfl, rx, a', ha, ea⟩ := headResult v m hx left
      obtain ⟨_, y', right, step⟩ := splitRun rest
      obtain ⟨rfl, ry, b', hb, eb⟩ := headResult v m hy right
      suffices Solves n σ t a' b' by
        obtain ⟨τ, vt, e, eq⟩ := this
        exact ⟨τ, vt, e, (e hx ha ea).trans (eq.trans (e hy hb eb).symm)⟩
      have xa := ha
      have yb := hb
      cases ha <;> cases hb <;> simp only [pureBind] at step
      all_goals first
        | exact False.elim (impossible step)
        | exact solve v (Ready.free rx) yb m step
        | exact Solves.symm (solve v (Ready.free ry) xa m step)
        | skip
      all_goals try
        change Done _ (.ok ()) _ () at step
        cases step
        exact ⟨_, v, Extends.refl, rfl⟩
      · rename_i i _ j _
        split at step
        · rename_i same
          have e : i = j := by have := eq_of_beq same; omega
          cases step
          subst j
          exact ⟨_, v, Extends.refl, rfl⟩
        · exact unionRoots v (Ready.free rx) (Ready.free ry) step
      · rename_i ax _ _ by'
        obtain ⟨_, vt, e, eq⟩ := many _ _ v ax by' step
        exact ⟨_, vt, e, by simp only [applyTy, eq]⟩
      · rename_i c ax _ _ d by'
        split at step
        · rename_i same
          obtain ⟨_, vt, e, eq⟩ := many _ _ v ax by' step
          exact ⟨_, vt, e, by simp only [applyTy, eq, eq_of_beq same]⟩
        · exact False.elim (impossible step)
    · intro s σ t xs ys as bs x y v ha hb h
      cases ha <;> cases hb <;> rw [unify_each, pureBind] at h
      · cases h; exact ⟨_, v, Extends.refl, rfl⟩
      · exact False.elim (impossible h)
      · exact False.elim (impossible h)
      · rename_i ax axs _ _ _ _ by' bys
        obtain ⟨u, _, one, rest⟩ := splitRun h
        obtain ⟨τ, vu, e, eq⟩ := ty v ax by' one
        obtain ⟨υ, vt, e', eq'⟩ := many x y vu axs bys rest
        exact ⟨υ, vt, Extends.trans e e', by simp only [List.map_cons, e' ax by' eq, eq']⟩

-- For every successful execution of the extracted solver, exhibit a
-- substitution for the final forest that equates the original inputs.
theorem unify_sound (v : Valid n s σ) (hx : Shape (In n) x a) (hy : Shape (In n) y b)
    (fuel : Nat) (run : Done s (unify_v fuel x y) t ()) :
    ∃ τ, Valid n t τ ∧ Extends σ τ ∧ applyTy τ a = applyTy τ b :=
  (together n fuel).1 v hx hy run

-- Read both original inputs through any snapshot of the resulting
-- forest. Both zonks, if they finish, represent the same abstract type.
theorem same_readback (v : Valid n s σ) (hx : Shape (In n) x a) (hy : Shape (In n) y b)
    (fuel : Nat) (run : Done s (unify_v fuel x y) t ()) (read : Snapshot)
    (live : ∀ i : Nat, i < n → ∃ r d, Find t i r d ∧ read i = some ((r : Int), d))
    (outside : ∀ i : Nat, n ≤ i → read i = none) :
    ∃ answer, ∀ k,
      Reads read (fun z => Represents z answer) (zonk_v k x) ∧
      Reads read (fun z => Represents z answer) (zonk_v k y) := by
  obtain ⟨τ, vt, _, eq⟩ := unify_sound v hx hy fuel run
  have model := snapshot vt read live outside
  refine ⟨applyTy τ a, fun k => ⟨zonk_refines_substitution read τ model k x a hx.rep, ?_⟩⟩
  rw [eq]
  exact zonk_refines_substitution read τ model k y b hy.rep

-- This tuple forces both union and assignment. The second component
-- looks through the link created by the first component.
private def linked := join blank 0 1 .TyUnsolved
private def finalHeap := write linked 0 (.root (.TySolved .VInt))

example : Done blank
    (unify_v 16 (.VTuple [.VMeta 0, .VMeta 1]) (.VTuple [.VMeta 1, .VInt])) finalHeap () := by
  refine Done.read (i := 0) (d := .TyUnsolved) (.here rfl) ?_
  refine Done.read (i := 1) (d := .TyUnsolved) (.here rfl) ?_
  refine Done.union (fuel := 2) (v := .TyUnsolved) (.here rfl) (.here rfl)
    (by decide) rfl ?_
  refine Done.read (i := 1) (d := .TyUnsolved) (.next (j := 0) rfl (.here rfl)) ?_
  exact Done.set (i := 0) (old := .TyUnsolved) (.here rfl) .ok

open PrismExtract.Control.Solve PrismExtract.Data.PagedArray

abbrev Pages := PagedArray («@Slot» Sol)

def encode : Forest.Slot → «@Slot» Sol
  | .root d => .Root d
  | .parent i => .Parent i

-- The storage assumption concerns individual page reads only. The
-- parent chase is the compiler's actual extracted find_slot recursion.
structure Backed (n : Nat) (s : Heap) (pages : Pages) : Prop where
  bounded : ∀ i j, i < n → s i = .parent j → j < n
  slot : ∀ i : Nat, i < n → ∀ k,
    @paged_get _ Sol k pages i = .ok (some (encode (s i))) ∨
    @paged_get _ Sol k pages i = .error .exhausted

theorem lookup_refines (mem : Backed n s pages) (hi : i < n) (path : Find s i r d)
    (k : Nat) :
    @find_slot Sol Sol k pages i = .ok (some ((r : Int), d)) ∨
    @find_slot Sol Sol k pages i = .error .exhausted := by
  induction path generalizing k with
  | @here i d val =>
    cases k with
    | zero => exact .inr rfl
    | succ k =>
      rw [find_slot]
      rcases mem.slot i hi k with read | stop
      · rw [read, val]; exact .inl rfl
      · rw [stop]; exact .inr rfl
  | @next i j _ _ edge _ ih =>
    cases k with
    | zero => exact .inr rfl
    | succ k =>
      rw [find_slot]
      rcases mem.slot i hi k with read | stop
      · rw [read, edge]; exact ih (mem.bounded i j hi edge) k
      · rw [stop]; exact .inr rfl

-- A concrete paged forest with the link and solution from the tuple above.
example : @find_slot Sol Sol 32 (.Page #[.Root (.TySolved .VInt), .Parent 0]) 1 =
    .ok (some (0, .TySolved .VInt)) := by rfl

end Unification
