import RowScope

open PrismExtract PrismExtract.Solve PrismExtract.Data.Map Forest Unification ClosedRows

namespace RowCollector

-- The occurs check consults an AVL set even for type metavariables.
-- Check the extracted code cannot use the solver while building that set.
abbrev Quiet (p : Run α) := Paging.Ensures (fun _ => True) p
theorem go {p : Run α} {f : α → Run β} (h : Quiet p) (k : ∀ x, Quiet (f x)) :
    Quiet (p.bind f) := h.bind fun x _ => k x

abbrev Tree := PrismExtract.Map Int Unit Canonical
abbrev Path := «@InsertPath» Int Unit Canonical
variable (m : Nat) (t : Tree)

local macro "quiet_steps" : tactic => `(tactic|
  repeat' first | exact Paging.exhausted | exact Paging.success trivial | apply go | (intro) | split)

theorem height : Quiet (map_height m t) := by
  cases m <;> cases t <;> quiet_steps

theorem maximum (x y : Int) : Quiet (PrismExtract.max m x y) := by
  cases m <;> rw [PrismExtract.max] <;> quiet_steps

theorem parent (x y : Int) : Quiet (parent_height m x y) := by
  cases m <;> simp only [parent_height]
  all_goals repeat' first
        | apply maximum
        | exact Paging.exhausted
        | exact Paging.success trivial
        | apply go
        | intro

theorem bf : Quiet (map_bf m t) := by
  cases m <;> cases t <;> simp only [map_bf]
  all_goals repeat' first | apply height | quiet_steps; done | apply go | intro

theorem node (x : Int) (v : Unit) (r : Tree) : Quiet (map_node m x v t r) := by
  cases m <;> simp only [map_node]
  all_goals repeat' first
        | apply height
        | apply parent
        | exact Paging.exhausted
        | exact Paging.success trivial
        | apply go
        | intro

local macro "rotations" : tactic => `(tactic|
  repeat' first
        | apply node
        | exact Paging.exhausted
        | exact Paging.success trivial
        | apply go
        | (intro)
        | split)

theorem left : Quiet (map_rot_left m t) := by
  unfold map_rot_left
  all_goals rotations

theorem right : Quiet (map_rot_right m t) := by
  unfold map_rot_right
  all_goals rotations

local macro "balance_steps" : tactic => `(tactic|
  repeat' first
        | apply bf
        | apply left
        | apply right
        | apply height
        | apply parent
        | apply node
        | exact Paging.exhausted
        | exact Paging.success trivial
        | apply go
        | (intro)
        | split)

set_option maxHeartbeats 1500000 in
theorem balance (x : Int) : Quiet (balance_by m t x) := by
  unfold balance_by
  all_goals balance_steps

theorem rebuild (p : Path) : Quiet (rebuild_insert m t p) := by
  induction m generalizing t p with
  | zero => exact Paging.exhausted
  | succ m ih =>
    cases p <;> rw [rebuild_insert]
    all_goals repeat' first
        | apply balance
        | apply ih
        | apply height
        | apply parent
        | exact Paging.success trivial
        | apply go
        | (intro)
        | split

def cmp (a b : Int) : Run Int :=
  if decide (a < b) then .ok (-1) else if decide (a > b) then .ok 1 else .ok 0

theorem insert (x : Int) (p : Path) :
    Quiet (insert_path m cmp (fun a b => .ok (a == b)) x () t p) := by
  induction m generalizing t p with
  | zero => exact Paging.exhausted
  | succ m ih =>
    cases t <;> rw [insert_path]
    all_goals repeat' first
        | apply rebuild
        | apply ih
        | apply height
        | apply node
        | exact Paging.success trivial
        | apply go
        | (intro)
        | split
        | unfold cmp

theorem lookup (x : Int) : Quiet (map_lookup m cmp (fun a b => .ok (a == b)) x t) := by
  induction m generalizing t with
  | zero => exact Paging.exhausted
  | succ m ih =>
    cases t <;> rw [map_lookup]
    all_goals repeat' first | apply ih | exact Paging.success trivial | apply go | (intro) | split | unfold cmp

theorem add (x : Int) (s : «@Seen») : Quiet (add_int m s x) := by
  cases m with
  | zero => exact Paging.exhausted
  | succ k =>
    cases s
    simp only [add_int, pureBind]
    apply go
    · cases k with
      | zero => exact Paging.exhausted
      | succ j =>
        cases j with
        | zero => exact Paging.exhausted
        | succ i =>
          rw [Data.Set.set_member,map_member]
          apply go
          · exact lookup _ _ _
          · intro y; cases i <;> cases y <;> quiet_steps
    intro flag
    split
    · exact Paging.success trivial
    · apply go
      · cases k with
        | zero => exact Paging.exhausted
        | succ j =>
          cases j with
          | zero => exact Paging.exhausted
          | succ i => exact insert _ _ _ _
      · intro; exact Paging.success trivial

theorem collect :
    (∀ {x a}, Represents x a → ∀ acc, Quiet (read_v m x acc)) ∧
    (∀ {xs ts}, Spine xs ts → ∀ acc, Quiet (read_each m xs acc)) := by
  induction m with
  | zero => constructor <;> intros <;> exact Paging.exhausted
  | succ k ih =>
    constructor
    · intro x a h acc
      cases h with
      | hole =>
        cases acc with
        | Seek | Found => exact Paging.success trivial
        | Collect a =>
          refine go ?_ (fun _ => Paging.success trivial)
          cases k with
          | zero => exact Paging.exhausted
          | succ k =>
            cases a
            simp only [add_ty_meta,pureBind]
            exact go (add _ _ _) fun _ => go (add _ _ _) fun _ => Paging.success trivial
      | tuple h | con h => exact ih.2 h acc
      | _ => exact Paging.success trivial
    · intro xs ts h acc
      cases acc with
      | Found => exact Paging.success trivial
      | Collect a | Seek a =>
        cases h with
        | nil => exact Paging.success trivial
        | cons h rest => exact go (ih.1 h _) (ih.2 rest)

theorem labels (ls : Labels n xs as) (acc : «@Reading») :
    Quiet (read_labels m xs acc) := by
  induction m generalizing xs as acc with
  | zero => exact Paging.exhausted
  | succ k ih =>
    cases acc with
    | Found => exact Paging.success trivial
    | Collect a | Seek a =>
      cases ls with
      | nil => exact Paging.success trivial
      | cons args rest => exact go ((collect k).2 args.rep _) (ih rest)

theorem rev (xs ys : List Int) :
    Quiet (Data.List.foldl m (fun acc x => .ok (x :: acc)) ys xs) := by
  induction m generalizing xs ys with
  | zero => exact Paging.exhausted
  | succ k ih =>
    cases xs with
    | nil => exact Paging.success trivial
    | cons => exact ih _ _

theorem ids (s : «@Seen») : Quiet (seen_ids m s) := by
  cases s
  match m with
  | 0 | 1 => exact Paging.exhausted
  | _+2 => exact rev _ _ _

theorem free (ls : Labels n xs as) :
    Quiet (free_row_metas_row m (.Row xs .TailClosed)) := by
  cases m with
  | zero => exact Paging.exhausted
  | succ k =>
    rw [free_row_metas_row]
    refine go (go (go ?_ ?_) ?_) (ids k)
    · match k with
      | 0 | 1 | 2 => exact Paging.exhausted
      | _+3 => exact Paging.success trivial
    · intro acc
      cases k with
      | zero => exact Paging.exhausted
      | succ j =>
        simp only [fm_row, pureBind]
        refine go ?_ (fun x => by cases x <;> exact Paging.success trivial)
        cases j with
        | zero => exact Paging.exhausted
        | succ i => exact go (labels i ls (.Collect acc)) fun _ => Paging.success trivial
    · rintro ⟨_,_,_⟩; exact Paging.success trivial

theorem elem (xs : List Int) (x : Int) : Quiet (elem_int m xs x) := by
  induction m generalizing xs with
  | zero => exact Paging.exhausted
  | succ k ih =>
    cases xs with
    | nil => exact Paging.success trivial
    | cons =>
      rw [elem_int,pureBind]
      split
      · exact Paging.success trivial
      · exact ih _

end RowCollector
