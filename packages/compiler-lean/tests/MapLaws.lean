import Maps

namespace PrismExtract

open Data.Map

variable {V P : Type}

/-- Specialize only the key type, leaving values and the phantom parameter free. -/
abbrev TreeMap (V P : Type) := Map Int V P

/-- Ignore cached heights. Preserve every key and value in traversal order. -/
def entries : TreeMap V P → List (Int × V)
  | .Tip => []
  | .Bin _ k v l r => entries l ++ (k, v) :: entries r

@[simp]
private theorem node_entries
    (k : Int)
    (v : V)
    (l r : TreeMap V P) : entries (map_node k v l r) = entries l ++ (k, v) :: entries r := rfl

@[simp]
private theorem left_entries (m : TreeMap V P) : entries (map_rot_left m) = entries m := by
  cases m with
    | Tip => rfl
    | Bin _ _ _ _ r => cases r <;> simp [map_rot_left, entries, List.append_assoc]

@[simp]
private theorem right_entries (m : TreeMap V P) : entries (map_rot_right m) = entries m := by
  cases m with
    | Tip => rfl
    | Bin _ _ _ l _ => cases l <;> simp [map_rot_right, entries, List.append_assoc]

@[simp]
theorem balance_entries (m : TreeMap V P) (bf : Int) : entries (balance_by m bf) = entries m := by
  cases m with
    | Tip => simp [balance_by] <;> split <;> simp
    | Bin h k v l r =>
      simp only [balance_by]
      split <;> repeat' first | split | simp [entries]

/-- Inorder traversal visits keys in strictly increasing order. -/
def Ordered (m : TreeMap V P) : Prop := (entries m).Pairwise fun a b => a.1 < b.1

private theorem ordered_node
    (h k : Int)
    (v : V)
    (l r : TreeMap V P) :
    Ordered (.Bin h k v l r) ↔
      Ordered l ∧ Ordered r ∧ (∀ a ∈ entries l, a.1 < k) ∧ (∀ b ∈ entries r, k < b.1) := by
  simp only [Ordered, entries, List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨hl, ⟨right, hr⟩, across⟩
    exact ⟨hl, hr, fun a ha => across a ha (k, v) (by simp), right⟩
  · rintro ⟨hl, hr, left, right⟩
    refine ⟨hl, ⟨right, hr⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact left a ha
    · exact Int.lt_trans (left a ha) (right b hb)

-- The extracted dictionary arguments remain explicit. The equality slot
-- can be arbitrary because these two definitions never branch on it.
variable (cmp : Int → Int → Int) (eq : Int → Int → Bool)

/-- Only the sign of the dictionary result matters. -/
structure Compares (c : Int → Int → Int) : Prop where
  lt : ∀ a b, c a b < 0 ↔ a < b
  gt : ∀ a b, c a b > 0 ↔ b < a

-- The specification descends recursively and balances on the way out.
-- The extracted code instead saves the untouched sibling at each step.
private def insertTree (x : Int) (y : V) : TreeMap V P → TreeMap V P
  | .Tip => map_node x y .Tip .Tip
  | .Bin _ k v l r =>
    if cmp x k < 0 then
      let left := insertTree x y l
      balance_by (map_node k v left r) (map_height left - map_height r)
    else if cmp x k > 0 then
      let right := insertTree x y r
      balance_by (map_node k v l right) (map_height l - map_height right)
    else map_node k y l r

/-- Inserting under any pending path gives the same tree as completing
the local insertion first, then rebuilding the enclosing path. -/
private theorem insert_path_eq (x : Int) (y : V) (m : TreeMap V P)
    (path : «@InsertPath» Int V P) :
    insert_path cmp eq x y m path = rebuild_insert (insertTree cmp x y m) path := by
  induction m generalizing path with
  | Tip => rfl
  | Bin _ k v l r il ir =>
    rw [insert_path, insertTree]
    simp only [decide_eq_true_eq]
    split
    · rw [il]; rfl
    · split
      · rw [ir]; rfl
      · rfl

private theorem insert_eq (x : Int) (y : V) (m : TreeMap V P) :
    map_insert cmp eq x y m = insertTree cmp x y m := by
  rw [map_insert, insert_path_eq]
  rfl

private theorem insert_mem
    (law : Compares cmp)
    (m : TreeMap V P)
    (x : Int)
    (y : V) : (x, y) ∈ entries (insertTree cmp x y m) := by
  induction m with
    | Tip => simp [insertTree, entries]
    | Bin h k v l r il ir =>
      rw [insertTree]
      split
      · simp [il]
      · split
        · simp [ir]
        · rename_i a b
          simp [law.lt, law.gt] at a b
          have hk : x = k := by omega
          simp [hk]

private theorem insert_origin
    (law : Compares cmp)
    (m : TreeMap V P)
    (x : Int)
    (y : V)
    (p : Int × V)
    (mem : p ∈ entries (insertTree cmp x y m)) : p.1 = x ∨ p ∈ entries m := by
  induction m with
    | Tip =>
      simp [insertTree, entries] at mem
      simp [mem]
    | Bin h k v l r il ir =>
      rw [insertTree] at mem
      split at mem
      · simp only [balance_entries, node_entries, List.mem_append, List.mem_cons] at mem
        simp only [entries, List.mem_append, List.mem_cons]
        grind
      · split at mem
        · simp only [balance_entries, node_entries, List.mem_append, List.mem_cons] at mem
          simp only [entries, List.mem_append, List.mem_cons]
          grind
        · rename_i a b
          simp [law.lt, law.gt] at a b
          simp only [node_entries, List.mem_append, List.mem_cons] at mem
          simp only [entries, List.mem_append, List.mem_cons]
          grind

private theorem ordered_balance_node
    (k : Int)
    (v : V)
    (l r : TreeMap V P) :
    Ordered (balance_by (map_node k v l r) (map_height l - map_height r)) ↔
      Ordered (.Bin 0 k v l r) := by
  simp [Ordered, entries]

private theorem insert_bound
    (law : Compares cmp)
    (m : TreeMap V P)
    (x : Int)
    (y : V)
    (bound : Int → Prop)
    (fresh : bound x)
    (old : ∀ a ∈ entries m, bound a.1) : ∀ a ∈ entries (insertTree cmp x y m), bound a.1 := by
  intro a ha
  rcases insert_origin cmp law m x y a ha with hx | hx
  · exact hx.symm ▸ fresh
  · exact old a hx

/-- Insertion and rebalancing preserve strict key order. -/
private theorem tree_ordered
    (law : Compares cmp)
    (x : Int)
    (y : V)
    (m : TreeMap V P)
    (ok : Ordered m) : Ordered (insertTree cmp x y m) := by
  induction m with
    | Tip => simp [insertTree, Ordered, entries]
    | Bin h k v l r il ir =>
      obtain ⟨hl, hr, lo, hi⟩ := (ordered_node ..).mp ok
      rw [insertTree]
      simp only [law.lt, law.gt]
      split
      · rename_i lt
        rw [ordered_balance_node, ordered_node]
        exact ⟨il hl, hr, insert_bound cmp law l x y (· < k) lt lo, hi⟩
      · split
        · rename_i gt
          rw [ordered_balance_node, ordered_node]
          exact ⟨hl, ir hr, lo, insert_bound cmp law r x y (k < ·) gt hi⟩
        · exact (ordered_node 0 k y l r).mpr ⟨hl, hr, lo, hi⟩

theorem insert_ordered (law : Compares cmp) (x : Int) (y : V) (m : TreeMap V P)
    (ok : Ordered m) : Ordered (map_insert cmp eq x y m) := by
  rw [insert_eq]
  exact tree_ordered cmp law x y m ok

private theorem lookup_mem
    (law : Compares cmp)
    (x : Int)
    (y : V)
    (m : TreeMap V P)
    (ok : Ordered m)
    (mem : (x, y) ∈ entries m) : map_lookup cmp eq x m = some y := by
  induction m with
    | Tip => simp [entries] at mem
    | Bin h k v l r il ir =>
      obtain ⟨hl, hr, lo, hi⟩ := (ordered_node ..).mp ok
      simp only [entries, List.mem_append, List.mem_cons, Prod.mk.injEq] at mem
      rw [map_lookup]
      simp only [decide_eq_true_eq, law.lt, law.gt]
      rcases mem with ha | ⟨rfl, rfl⟩ | hb
      · have lt : x < k := lo (x, y) ha
        simp [lt, il hl ha]
      · simp
      · have gt : k < x := hi (x, y) hb
        have hn : ¬x < k := by omega
        simp [hn, gt, ir hr hb]

/-- A lookup sees the new value, including when the key was already present. -/
theorem lookup_insert
    (law : Compares cmp)
    (x : Int)
    (y : V)
    (m : TreeMap V P)
    (ok : Ordered m) : map_lookup cmp eq x (map_insert cmp eq x y m) = some y := by
  apply lookup_mem cmp eq law x y _ (insert_ordered cmp eq law x y m ok)
  rw [insert_eq]
  exact insert_mem cmp law m x y

theorem sign_compare : Compares (fun x y => if x < y then -1 else if x > y then 1 else 0) := by
  constructor <;> intro x y <;> split <;> first | omega | split <;> omega

#print axioms insert_path_eq
#print axioms insert_ordered
#print axioms lookup_insert

end PrismExtract
