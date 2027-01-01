import ZonkLaws

open PrismExtract Prism.Tc
open PrismExtract.Solve hiding Subst

namespace Forest

-- The first-order fragment, indexed by which metavariables are legal.
mutual
inductive Shape (P : Nat → Prop) : VTy → Ty → Prop where
  | int : Shape P .VInt .int
  | bool : Shape P .VBool .bool
  | unit : Shape P .VUnit .unit
  | float : Shape P .VFloat .float
  | str : Shape P .VString .str
  | hole (i : Nat) : P i → Shape P (.VMeta i) (.exist i)
  | tuple : Items P xs ts → Shape P (.VTuple xs) (.tuple ts)
  | con : Items P xs ts → Shape P (.VCon c xs) (.con c ts)

inductive Items (P : Nat → Prop) : List VTy → List Ty → Prop where
  | nil : Items P [] []
  | cons : Shape P x t → Items P xs ts → Items P (x :: xs) (t :: ts)
end

variable {P Q : Nat → Prop} {x y : VTy} {a b : Ty} {σ τ : Subst}

mutual
theorem Shape.weaken {x a} (h : Shape P x a) (le : ∀ i, P i → Q i) : Shape Q x a := by
  cases h with
  | hole i hi => exact .hole i (le i hi)
  | tuple hs => exact .tuple (hs.weaken le)
  | con hs => exact .con (hs.weaken le)
  | _ => constructor
theorem Items.weaken (h : Items P xs ts) (le : ∀ i, P i → Q i) : Items Q xs ts := by
  cases h with
  | nil => exact .nil
  | cons u v => exact .cons (u.weaken le) (v.weaken le)
end

mutual
theorem Shape.rep {x a} (h : Shape P x a) : Represents x a := by
  cases h with
  | hole i => exact .hole i
  | tuple hs => exact .tuple hs.rep
  | con hs => exact .con hs.rep
  | _ => constructor
theorem Items.rep (h : Items P xs ts) : Spine xs ts := by
  cases h with
  | nil => exact .nil
  | cons u v => exact .cons u.rep v.rep
end

-- Applying a later solution to earlier results preserves earlier equations.
mutual
theorem Shape.mapEq {x a} (h : Shape P x a) (δ : Subst)
    (hole : ∀ i, P i → applyTy τ (.exist i) = applyTy δ (applyTy σ (.exist i))) :
    applyTy τ a = applyTy δ (applyTy σ a) := by
  cases h with
  | hole i hi => exact hole i hi
  | tuple hs | con hs =>
    simp only [applyTy]
    rw [hs.mapEq δ hole]
  | _ => simp [applyTy]
theorem Items.mapEq (h : Items P xs ts) (δ : Subst)
    (hole : ∀ i, P i → applyTy τ (.exist i) = applyTy δ (applyTy σ (.exist i))) :
    ts.map (applyTy τ) = (ts.map (applyTy σ)).map (applyTy δ) := by
  cases h with
  | nil => rfl
  | cons u v => simp only [List.map_cons, u.mapEq δ hole, v.mapEq δ hole]
end

inductive Slot where
  | root (value : Sol)
  | parent (key : Nat)

abbrev Heap := Nat → Slot

-- Relational meaning of find_slot on allocated indices, independent of paging.
inductive Find (s : Heap) : Nat → Nat → Sol → Prop where
  | here : s i = .root d → Find s i i d
  | next : s i = .parent j → Find s j r d → Find s i r d

variable {s t : Heap} {n i j r : Nat} {d : Sol}

theorem Find.unique (p : Find s i r d) (p' : Find s i r' d') : r = r' ∧ d = d' := by
  induction p generalizing r' d' with
  | here h => cases p' with
    | here h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    | next h' => rw [h] at h'; contradiction
  | next h _ ih => cases p' with
    | here h' => rw [h] at h'; contradiction
    | next h' p => rw [h] at h'; cases h'; exact ih p

def write (s : Heap) (i : Nat) (v : Slot) : Heap :=
  fun j => if j = i then v else s j

theorem Find.update (p : Find s i r d) (old : s j = .root .TyUnsolved)
    (v : Slot) (step : Find (write s j v) r k e) : Find (write s j v) i k e := by
  induction p with
  | here => exact step
  | @next a b _ _ link _ ih =>
    have ne : a ≠ j := by rintro rfl; rw [old] at link; contradiction
    exact .next (by simp [write, ne, link]) (ih step)


abbrev In (n i : Nat) := i < n
abbrev Free (n : Nat) (s : Heap) (i : Nat) := i < n ∧ s i = .root .TyUnsolved

def Answer (n : Nat) (σ : Subst) (i r : Nat) : Sol → Prop
  | .TyUnsolved => applyTy σ (.exist i) = .exist r
  | .TySolved x => ∃ t, Shape (In n) x t ∧ applyTy σ (.exist i) = applyTy σ t
  | _ => False

-- Every allocated key reaches a live root and its solution denotes the
-- same type as the key. Keys outside this run have no substitution.
structure Valid (n : Nat) (s : Heap) (σ : Subst) : Prop where
  live : ∀ i, i < n → ∃ r d, Find s i r d ∧ r < n ∧ Answer n σ i r d
  outside : ∀ i, n ≤ i → applyTy σ (.exist i) = .exist i

theorem Find.root (p : Find s i r d) : s r = .root d := by
  induction p with
  | here h => exact h
  | next _ _ ih => exact ih

theorem Valid.read (v : Valid n s σ) (hi : i < n) (p : Find s i r d) :
    r < n ∧ Answer n σ i r d := by
  obtain ⟨_, _, p', h⟩ := v.live i hi
  obtain ⟨rfl, rfl⟩ := p.unique p'
  exact h

theorem Valid.fixed (v : Valid n s σ) (h : Free n s i) :
    applyTy σ (.exist i) = .exist i := (v.read h.1 (.here h.2)).2

def Extends (σ τ : Subst) :=
  ∀ {P : Nat → Prop} {x y a b}, Shape P x a → Shape P y b →
    applyTy σ a = applyTy σ b → applyTy τ a = applyTy τ b

theorem Extends.refl : Extends σ σ := fun _ _ h => h
theorem Extends.trans (a : Extends σ τ) (b : Extends τ υ) : Extends σ υ :=
  fun x y h => b x y (a x y h)

def single (j : Nat) (a : Ty) : Subst :=
  ⟨fun i => if i = j then some a else none, fun _ => none⟩

def compose (σ δ : Subst) : Subst :=
  ⟨fun i => some (applyTy δ (applyTy σ (.exist i))), fun _ => none⟩

theorem composed (δ : Subst) (h : Shape P x a) :
    applyTy (compose σ δ) a = applyTy δ (applyTy σ a) :=
  h.mapEq δ (fun _ _ => by simp [compose, applyTy])

theorem extends_compose (σ δ : Subst) : Extends σ (compose σ δ) := by
  intro P x y a b hx hy e
  rw [composed δ hx, composed δ hy, e]

-- A single redirection or assignment changes one unsolved root. Paths
-- ending elsewhere and solutions mentioning this root must remain valid.
theorem changeRoot (v : Valid n s σ) (hj : Free n s j) (a : Ty) (slot : Slot)
    (step : ∃ k e, Find (write s j slot) j k e ∧ k < n ∧
      Answer n (compose σ (single j a)) j k e) :
    Valid n (write s j slot) (compose σ (single j a)) := by
  constructor
  · intro i hi
    obtain ⟨r, d, path, hr, ans⟩ := v.live i hi
    by_cases h : r = j
    · subst r
      obtain ⟨_, rfl⟩ := (Find.here hj.2).unique (Find.here path.root)
      obtain ⟨k, e, pk, hk, ak⟩ := step
      refine ⟨k, e, path.update hj.2 slot pk, hk, ?_⟩
      have same : applyTy (compose σ (single j a)) (.exist i) =
          applyTy (compose σ (single j a)) (.exist j) :=
        extends_compose σ _ (Shape.hole (P := In n) i hi) (.hole j hj.1)
          (Eq.trans ans (v.fixed hj).symm)
      cases e <;> simp only [Answer, same] at ak ⊢ <;> exact ak
    · have pr : Find (write s j slot) r r d := .here (by simp [write, h, path.root])
      refine ⟨r, d, path.update hj.2 slot pr, hr, ?_⟩
      cases d with
      | TyUnsolved =>
        change applyTy σ (.exist i) = .exist r at ans
        change applyTy (compose σ (single j a)) (.exist i) = .exist r
        rw [composed _ (Shape.hole (P := In n) i hi), ans]
        simp [applyTy, single, h]
      | TySolved x =>
        obtain ⟨t, ht, he⟩ := ans
        exact ⟨t, ht, extends_compose σ _ (.hole i hi) ht he⟩
      | _ => contradiction
  · intro i hi
    have ne : i ≠ j := Nat.ne_of_gt (Nat.lt_of_lt_of_le hj.1 hi)
    rw [composed _ (Shape.hole (P := fun _ => True) i trivial), v.outside i hi]
    simp [applyTy, single, ne]

theorem Shape.fixed {δ : Subst} (h : Shape P x a)
    (fix : ∀ k, P k → applyTy δ (.exist k) = .exist k) : applyTy δ a = a := by
  have z : ∀ t, applyTy ⟨fun _ => none, fun _ => none⟩ t = t := by
    intro t
    induction t using Ty.rec (motive_2 := fun r =>
      applyRow ⟨fun _ => none, fun _ => none⟩ r = r)
      (motive_3 := fun ts => ts.map (applyTy ⟨fun _ => none, fun _ => none⟩) = ts) <;>
      simp_all [applyTy, applyRow]
  have m := h.mapEq (σ := ⟨fun _ => none, fun _ => none⟩) (τ := δ)
    ⟨fun _ => none, fun _ => none⟩ (fun k hk => by rw [z, z, fix k hk])
  rwa [z, z] at m

theorem assign (v : Valid n s σ) (hj : Free n s j)
    (h : Shape (fun k => Free n s k ∧ k ≠ j) x a) :
    ∃ τ, Valid n (write s j (.root (.TySolved x))) τ ∧ Extends σ τ ∧
      applyTy τ (.exist j) = applyTy τ a := by
  let τ := compose σ (single j a)
  have eq : applyTy τ (.exist j) = applyTy τ a := by
    unfold τ
    rw [composed _ (Shape.hole (P := In n) j hj.1), v.fixed hj, composed _ h,
      h.fixed (δ := σ) (fun _ f => v.fixed f.1),
      h.fixed (δ := single j a) (fun _ f => by simp [single, applyTy, f.2])]
    simp [applyTy, single]
  refine ⟨τ, changeRoot v hj a _ ?_, extends_compose σ _, eq⟩
  exact ⟨j, .TySolved x, .here (by simp [write]), hj.1,
    a, h.weaken (fun _ f => f.1.1), eq⟩

theorem redirect (v : Valid n s σ) (hj : Free n s j) (hi : Free n s i) (ne : i ≠ j) :
    ∃ τ, Valid n (write s j (.parent i)) τ ∧ Extends σ τ ∧
      applyTy τ (.exist j) = applyTy τ (.exist i) := by
  have eq : applyTy (compose σ (single j (.exist i))) (.exist j) = .exist i := by
    rw [composed _ (Shape.hole (P := In n) j hj.1), v.fixed hj]
    simp [applyTy, single]
  refine ⟨_, changeRoot v hj (.exist i) _ ?_, extends_compose σ _, ?_⟩
  · exact ⟨i, .TyUnsolved, .next (j := i) (by simp [write])
      (.here (by simp [write, ne, hi.2])), hi.1, eq⟩
  · rw [eq, composed _ (Shape.hole (P := In n) i hi.1), v.fixed hi]
    simp [applyTy, single, ne]

def blank : Heap := fun _ => .root .TyUnsolved

theorem fresh (n : Nat) : Valid n blank ⟨fun _ => none, fun _ => none⟩ := by
  constructor
  · exact fun i hi => ⟨i, .TyUnsolved, .here rfl, hi, by simp [Answer, applyTy]⟩
  · simp [applyTy]

-- Fresh allocation exposes the next initially blank slot. All existing
-- paths are unchanged, and a previously valid solution remains in scope.
theorem Valid.grow (v : Valid n s σ) (new : s n = .root .TyUnsolved) :
    Valid (n + 1) s σ := by
  constructor
  · intro i hi
    by_cases h : i = n
    · subst i
      exact ⟨n, .TyUnsolved, .here new, hi, v.outside n (Nat.le_refl _)⟩
    obtain ⟨r, d, p, hr, ans⟩ := v.live i (by omega)
    refine ⟨r, d, p, by omega, ?_⟩
    cases d with
    | TyUnsolved => exact ans
    | TySolved x =>
      obtain ⟨a, ha, eq⟩ := ans
      exact ⟨a, ha.weaken (fun _ h => Nat.lt_succ_of_lt h), eq⟩
    | _ => contradiction
  · exact fun i hi => v.outside i (by omega)

-- Connect the concrete paths to the existing snapshot refinement theorem.
theorem snapshot (v : Valid n s σ) (read : Snapshot)
    (live : ∀ i : Nat, i < n → ∃ r d, Find s i r d ∧ read i = some ((r : Int), d))
    (outside : ∀ i : Nat, n ≤ i → read i = none) : Models read σ := by
  intro i
  by_cases h : i < n
  · obtain ⟨r, d, p, e⟩ := live i h
    rw [e]
    have ans := (v.read h p).2
    cases d with
    | TyUnsolved => exact ⟨r, rfl, ans⟩
    | TySolved x =>
      obtain ⟨a, ha, eq⟩ := ans
      exact ⟨a, ha.rep, eq⟩
    | _ => contradiction
  · rw [outside i (by omega)]
    exact v.outside i (by omega)

end Forest
