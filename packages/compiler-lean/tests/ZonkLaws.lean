import Zonk
import Tc.Soundness

open PrismExtract Prism.Tc
open PrismExtract.Solve hiding Subst

-- Relate concrete constructors to the independent typechecker model.
-- The fragment includes arbitrarily nested constructor and tuple spines.
mutual
inductive Represents : VTy → Ty → Prop where
  | int : Represents .VInt .int
  | bool : Represents .VBool .bool
  | unit : Represents .VUnit .unit
  | float : Represents .VFloat .float
  | str : Represents .VString .str
  | hole (i : Nat) : Represents (.VMeta i) (.exist i)
  | tuple : Spine xs ts → Represents (.VTuple xs) (.tuple ts)
  | con : Spine xs ts → Represents (.VCon c xs) (.con c ts)

inductive Spine : List VTy → List Ty → Prop where
  | nil : Spine [] []
  | cons : Represents x t → Spine xs ts → Spine (x :: xs) (t :: ts)
end

abbrev Snapshot := Int → Option (Int × Sol)

-- A solved entry may itself contain metas. Following it must preserve
-- the abstract answer. An unsolved alias resolves to its representative.
def Models (store : Snapshot) (σ : Subst) : Prop :=
  ∀ i : Nat, match store i with
    | none => applyTy σ (.exist i) = .exist i
    | some (root, .TyUnsolved) =>
      ∃ j : Nat, root = j ∧ applyTy σ (.exist i) = .exist j
    | some (_, .TySolved x) =>
      ∃ t, Represents x t ∧ applyTy σ (.exist i) = applyTy σ t
    | _ => False

-- Only lookups, successful returns and explicit fuel exhaustion are legal.
-- A write, union, allocation or other failure cannot satisfy this relation.
inductive Reads (store : Snapshot) (post : α → Prop) : «#Run» Sol α → Prop where
  | ok : post x → Reads store post (.ok x)
  | exhausted : Reads store post (.error .exhausted)
  | find : Reads store post (k (store i)) → Reads store post (.op1 i k)

theorem Reads.bind {store : Snapshot} {p : α → Prop} {q : β → Prop}
    {m : «#Run» Sol α} {f : α → «#Run» Sol β} (h : Reads store p m)
    (next : ∀ x, p x → Reads store q (f x)) :
    Reads store q (m.bind f) := by
  induction h with
  | ok hp => exact next _ hp
  | exhausted => exact .exhausted
  | find _ ih => exact .find ih

private theorem both (store : Snapshot) (σ : Subst) (valid : Models store σ) (fuel : Nat) :
    (∀ x t, Represents x t →
      Reads store (fun y => Represents y (applyTy σ t)) (zonk_v fuel x)) ∧
    (∀ xs ts, Spine xs ts →
      Reads store (fun ys => Spine ys (ts.map (applyTy σ))) (zonk_each fuel xs)) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ => .exhausted, fun _ _ _ => .exhausted⟩
  | succ n ih =>
    obtain ⟨ty, spine⟩ := ih
    constructor
    · intro x t h
      cases h with
      | int => simp only [applyTy]; exact .ok .int
      | bool => simp only [applyTy]; exact .ok .bool
      | unit => simp only [applyTy]; exact .ok .unit
      | float => simp only [applyTy]; exact .ok .float
      | str => simp only [applyTy]; exact .ok .str
      | tuple hs => simp only [applyTy]; exact (spine _ _ hs).bind (fun _ hy => .ok (.tuple hy))
      | con hs =>
        simp only [applyTy]
        cases hs with
        | nil => exact .ok (.con .nil)
        | cons a b => exact (spine _ _ (.cons a b)).bind (fun _ hy => .ok (.con hy))
      | hole i =>
        have hm := valid i
        simp only [zonk_v, «#Run».bind, «#Run».fold]
        apply Reads.find
        cases e : store i with
        | none =>
          rw [e] at hm
          simp only [hm]
          exact .ok (.hole i)
        | some pair =>
          obtain ⟨root, value⟩ := pair
          rw [e] at hm
          cases value with
          | TyUnsolved =>
            obtain ⟨j, rfl, eq⟩ := hm
            rw [eq]
            exact .ok (.hole j)
          | TySolved x =>
            obtain ⟨t, ht, eq⟩ := hm
            rw [eq]
            exact ty _ _ ht
          | _ => contradiction
    · intro xs ts h
      cases h with
      | nil => exact .ok .nil
      | cons a b =>
        exact (ty _ _ a).bind fun _ hx =>
          (spine _ _ b).bind fun _ hxs => .ok (.cons hx hxs)

theorem zonk_refines_substitution (store : Snapshot) (σ : Subst) (valid : Models store σ)
    (fuel : Nat) (x : VTy) (t : Ty) (h : Represents x t) :
    Reads store (fun y => Represents y (applyTy σ t)) (zonk_v fuel x) :=
  (both store σ valid fuel).1 x t h

-- A second pass on a represented result has the same abstract answer
-- when the model's substitution is in normal form.
theorem zonk_again (store : Snapshot) (σ : Subst) (valid : Models store σ)
    (fixed : Zonked σ) (fuel : Nat) (x : VTy) (t : Ty) (h : Represents x (applyTy σ t)) :
    Reads store (fun y => Represents y (applyTy σ t)) (zonk_v fuel x) := by
  have again := zonk_refines_substitution store σ valid fuel x _ h
  rw [applyTy_idempotent_after_zonk σ t fixed] at again
  exact again

-- A concrete family of nonempty snapshots satisfying the relation.
example (i : Nat) : Models (fun key => if key = i then some (key, .TySolved .VInt) else none)
    ⟨fun key => if key = i then some .int else none, fun _ => none⟩ := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    exact ⟨.int, .int, by simp [applyTy]⟩
  · have ne : (j : Int) ≠ (i : Int) := by omega
    simp [ne, h, applyTy]
