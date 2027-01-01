import OccursLaws

open PrismExtract PrismExtract.Solve PrismExtract.Data.Map

namespace Collector

-- To prove membership we need only one direction from the AVL index.
-- If an id isn't in the ordered output, no node can claim it was seen.
abbrev Tree := PrismExtract.Map Int Unit Canonical
abbrev Path := «@InsertPath» Int Unit Canonical

def Missing (q : Int) : Tree → Prop
  | .Tip => True
  | .Bin _ k _ l r => q ≠ k ∧ Missing q l ∧ Missing q r

def Away (q : Int) : Path → Prop
  | .InsertRoot => True
  | .InsertLeft k _ t _ p | .InsertRight k _ t _ p =>
    q ≠ k ∧ Missing q t ∧ Away q p

def Post (p : α → Prop) (x : Except ExtractionStop α) : Prop :=
  ∀ a, x = .ok a → p a

theorem Post.bind {x : Except ExtractionStop α} {f : α → Except ExtractionStop β}
    {p : α → Prop} {r : β → Prop} (h : Post p x)
    (next : ∀ a, p a → Post r (f a)) : Post r (x.bind f) := by
  cases x with
  | error => simp [Post, Except.bind]
  | ok a => exact next a (h a rfl)

theorem skip {x : Except ExtractionStop α} {f : α → Except ExtractionStop β}
    {r : β → Prop} (next : ∀ a, Post r (f a)) : Post r (x.bind f) :=
  Post.bind (p := fun _ => True) (by simp [Post]) (fun a _ => next a)

theorem ret {a : α} {p : α → Prop} (h : p a) : Post p (.ok a) := by
  simpa [Post] using h

theorem stop {p : α → Prop} : Post p (.error .exhausted) := by simp [Post]

variable {q k : Int} {l r : Tree}

theorem node (n : Nat) (hk : q ≠ k) (hl : Missing q l) (hr : Missing q r) :
    Post (Missing q) (map_node n k () l r) := by
  cases n with
  | zero => exact stop
  | succ => exact skip fun _ => ret ⟨hk, hl, hr⟩

theorem left (n : Nat) (t : Tree) (h : Missing q t) :
    Post (Missing q) (map_rot_left n t) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases t with
    | Tip => exact ret h
    | Bin _ k _ a b =>
      cases b with
      | Tip => exact ret h
      | Bin =>
        obtain ⟨hk, ha, hj, hb, hc⟩ := h
        exact (node n hk ha hb).bind fun _ hl => node n hj hl hc

theorem right (n : Nat) (t : Tree) (h : Missing q t) :
    Post (Missing q) (map_rot_right n t) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases t with
    | Tip => exact ret h
    | Bin _ k _ a b =>
      cases a with
      | Tip => exact ret h
      | Bin =>
        obtain ⟨hk, ⟨hj, ha, hb⟩, hc⟩ := h
        exact (node n hk hb hc).bind fun _ hr => node n hj ha hr

theorem pure_bind (a : α) (f : α → Except ExtractionStop β) :
    Except.bind (.ok a) f = f a := rfl

theorem balance (n : Nat) (t : Tree) (d : Int) (h : Missing q t) :
    Post (Missing q) (balance_by n t d) := by
  cases n with
  | zero => exact stop
  | succ n =>
    simp only [balance_by, pure_bind]
    split
    · cases t with
      | Tip => exact ret h
      | Bin _ k _ a b =>
        apply skip
        intro flag
        split
        · obtain ⟨hk, ha, hb⟩ := h
          exact ((left n a ha).bind (fun _ hl => node n hk hl hb)).bind (right n)
        · exact right n _ h
    · split
      · cases t with
        | Tip => exact ret h
        | Bin _ k _ a b =>
          apply skip
          intro flag
          split
          · obtain ⟨hk, ha, hb⟩ := h
            exact ((right n b hb).bind (fun _ hr => node n hk ha hr)).bind (left n)
          · exact left n _ h
      · exact ret h

theorem reassoc (x : Except ExtractionStop α) (f : α → Except ExtractionStop β)
    (g : β → Except ExtractionStop γ) :
    Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) := by
  cases x <;> rfl

theorem rebuild (n : Nat) (t : Tree) (p : Path) (h : Missing q t) (hp : Away q p) :
    Post (Missing q) (rebuild_insert n t p) := by
  induction n generalizing t p with
  | zero => exact stop
  | succ n ih =>
    cases p with
    | InsertRoot => exact ret h
    | InsertLeft k _ s _ p | InsertRight k _ s _ p =>
      obtain ⟨hk, hs, hp⟩ := hp
      simp only [rebuild_insert, pure_bind, reassoc]
      apply skip
      intro ht
      apply skip
      intro hh
      refine Post.bind (p := Missing q) ?_ ?_
      · apply balance
        exact ⟨hk, by assumption, by assumption⟩
      · exact fun _ hv => ih _ _ hv hp

theorem path (n : Nat) (cmp eq) (t : Tree) (p : Path) (hk : q ≠ k)
    (h : Missing q t) (hp : Away q p) :
    Post (Missing q) (insert_path n cmp eq k () t p) := by
  induction n generalizing t p with
  | zero => exact stop
  | succ n ih =>
    cases t with
    | Tip =>
      exact (node n hk (l := .Tip) (r := .Tip) trivial trivial).bind
        fun _ hu => rebuild n _ p hu hp
    | Bin _ j _ a b =>
      obtain ⟨hj, ha, hb⟩ := h
      simp only [insert_path, pure_bind, reassoc]
      apply skip
      intro c
      split
      · apply skip
        intro height
        exact ih _ _ ha ⟨hj, hb, hp⟩
      · split
        · apply skip
          intro height
          exact ih _ _ hb ⟨hj, ha, hp⟩
        · exact (node n hj ha hb).bind fun _ hu => rebuild n _ p hu hp

theorem insert (n : Nat) (cmp eq) (t : Tree) (hk : q ≠ k) (h : Missing q t) :
    Post (Missing q) (Data.Set.set_insert n cmp eq k t) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases n with
    | zero => exact stop
    | succ n => exact path n cmp eq t .InsertRoot hk h trivial

def compareKey (a b : Int) : Except ExtractionStop Int :=
  if decide (a < b) then .ok (-1) else if decide (a > b) then .ok 1 else .ok 0

theorem absent (n : Nat) (eq) (t : Tree) (h : Missing q t) :
    Post (· = none) (map_lookup n compareKey eq q t) := by
  induction n generalizing t with
  | zero => exact stop
  | succ n ih =>
    cases t with
    | Tip => exact ret rfl
    | Bin _ j _ a b =>
      obtain ⟨hj, ha, hb⟩ := h
      rcases (show q < j ∨ q > j by omega) with lt | gt
      · simp only [map_lookup, compareKey, lt, pure_bind, decide_eq_true_eq]
        exact ih a ha
      · have nl : ¬ q < j := by omega
        simp only [map_lookup, compareKey, nl, gt, pure_bind, decide_eq_true_eq]
        exact ih b hb

theorem noHit (n : Nat) (eq) (t : Tree) (h : Missing q t) :
    Post (· = false) (Data.Set.set_member n compareKey eq q t) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases n with
    | zero => exact stop
    | succ n =>
      simp only [Data.Set.set_member, map_member]
      refine (absent n eq t h).bind ?_
      rintro _ rfl
      cases n with
      | zero => exact stop
      | succ => exact ret rfl

def Seen (q : Int) (P : Prop) : «@Seen» → Prop
  | .Seen m xs => (q ∈ xs ↔ P) ∧ (¬P → Missing q m)

def Tracks (q : Int) (P : Prop) : «@FreeMetas» → Prop
  | .FreeMetas _ seen _ => Seen q P seen

theorem recordId (n : Nat) (s : «@Seen») (x : Int) {P : Prop} (h : Seen q P s) :
    Post (Seen q (P ∨ q = x)) (add_int n s x) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases s with
    | Seen t xs =>
      obtain ⟨hx, hm⟩ := h
      simp only [add_int, pure_bind]
      refine Post.bind (p := fun b => b = true → q = x → P) ?_ ?_
      · intro b hb yes e
        subst x
        apply Classical.byContradiction
        intro hn
        have no := noHit n (fun a b => .ok (a == b)) t (hm hn) b hb
        simp [yes] at no
      · intro flag good
        split
        · rename_i yes
          apply ret
          simp only [Seen, hx]
          exact ⟨⟨Or.inl, fun v => v.elim id (good yes)⟩, fun hn => hm (fun p => hn (.inl p))⟩
        · refine Post.bind (p := fun u => ¬(P ∨ q = x) → Missing q u) ?_ ?_
          · intro u hu hn
            exact insert n _ _ t (fun e => hn (.inr e)) (hm (fun a => hn (.inl a))) u hu
          · intro u hu
            apply ret
            exact ⟨by simp [hx, or_comm], hu⟩

theorem addTy (n : Nat) (s : «@FreeMetas») (x : Int) {P : Prop} (h : Tracks q P s) :
    Post (Tracks q (P ∨ q = x)) (add_ty_meta n s x) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases s with
    | FreeMetas a t r =>
      simp only [add_ty_meta, pure_bind]
      exact skip fun _ => (recordId n t x h).bind fun _ h' => ret h'

theorem addRow (n : Nat) (s : «@FreeMetas») (x : Int) {P : Prop} (h : Tracks q P s) :
    Post (Tracks q P) (add_row_meta n s x) := by
  cases n with
  | zero => exact stop
  | succ n =>
    cases s
    simp only [add_row_meta, pure_bind]
    exact skip fun _ => skip fun _ => ret h

abbrev Acc := «@Reading»

-- The collection arm never switches to the rigid-name search.
def Collecting (q : Int) (P : Prop) : Acc → Prop
  | .Collect s => Tracks q P s
  | _ => False
def Collects (q : Int) (xs : List Int) (f : Acc → Except ExtractionStop Acc) :=
  ∀ (a : Acc) (P : Prop), Collecting q P a → Post (Collecting q (P ∨ q ∈ xs)) (f a)

theorem combine {xs ys f g} (h : Collects q xs f) (j : Collects q ys g) :
    Collects q (xs ++ ys) (fun a => Except.bind (f a) g) := by
  intro a P ha
  rw [List.mem_append, ← or_assoc]
  exact (h a P ha).bind fun b hb => j b _ hb

theorem empty : Collects q [] Except.ok := by
  intro a P ha
  simp only [List.not_mem_nil, or_false]
  exact ret ha

def rowIds : Row → List Int
  | .Row ls _ => labelMetas ls

theorem traversal (q : Int) (n : Nat) :
    (∀ t, Collects q (metas t) (read_v n t)) ∧
    (∀ ts, Collects q (manyMetas ts) (read_each n ts)) ∧
    (∀ c, Collects q (compMetas c) (read_c n c)) ∧
    (∀ ls, Collects q (labelMetas ls) (read_labels n ls)) ∧
    (∀ r, Collects q (rowIds r) (read_row n r)) := by
  induction n with
  | zero => simp [Collects, Post, read_v, read_each, read_c, read_labels, read_row]
  | succ n ih =>
    obtain ⟨ty, tys, comp, labels, row⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t
      intro acc P ha
      cases acc with
      | Found | Seek => contradiction
      | Collect a =>
       cases t with
       | VApp f xs => exact tys (f :: xs) _ P ha
       | VRow r => cases r; exact row _ _ P ha
       | VThunk c => exact comp c _ P ha
       | VTuple xs | VUnboxed _ xs | VCon _ xs => exact tys xs _ P ha
       | VUsage x _ | VForall _ x | VRowForall _ x => exact ty x _ P ha
       | VMeta i =>
         simp only [metas, List.mem_singleton]
         exact (addTy n a i ha).bind fun _ hb => ret hb
       | _ => exact empty _ P ha
    · intro ts acc P ha
      cases acc with
      | Found | Seek => contradiction
      | Collect a =>
        cases ts with
        | nil => exact empty _ P ha
        | cons x xs => exact combine (ty x) (tys xs) _ P ha
    · intro c acc P ha
      cases acc with
      | Found | Seek => contradiction
      | Collect a =>
        cases c with
        | CFun xs t => exact combine (tys xs) (comp t) _ P ha
        | CRet x r => cases r with | Row ls tail => exact combine (ty x) (row (.Row ls tail)) _ P ha
    · intro ls acc P ha
      cases acc with
      | Found | Seek => contradiction
      | Collect a =>
        cases ls with
        | nil => exact empty _ P ha
        | cons l rest => cases l with | Label _ xs => exact combine (tys xs) (labels rest) _ P ha
    · rintro ⟨ls, tail⟩ a P ha
      simp only [read_row, pure_bind, rowIds]
      refine (labels ls a P ha).bind ?_
      intro u hu
      cases u with
      | Found | Seek => contradiction
      | Collect v =>
        cases tail with
        | TailMeta i => exact (addRow n v i hu).bind fun _ hv => ret hv
        | _ => exact ret hu

theorem collected (q : Int) (n : Nat) (t : VTy) (a : «@FreeMetas») (ha : Tracks q False a) :
    Post (Tracks q (False ∨ q ∈ metas t)) (fm_v n t a) := by
  cases n with
  | zero => exact stop
  | succ n =>
    simp only [fm_v, pure_bind]
    refine ((traversal q n).1 t (.Collect a) False ha).bind ?_
    intro out h
    cases out with
    | Found | Seek => contradiction
    | Collect => exact ret h

theorem backwards (q : Int) (n : Nat) (xs ys : List Int) :
    Post (fun zs => q ∈ zs ↔ q ∈ xs ∨ q ∈ ys)
      (Data.List.foldl n (fun acc x => .ok (x :: acc)) ys xs) := by
  induction n generalizing xs ys with
  | zero => exact stop
  | succ n ih =>
    cases xs with
    | nil => exact ret (by simp)
    | cons x xs =>
      simpa only [Data.List.foldl, pure_bind, List.mem_cons, or_assoc, or_left_comm] using
        ih xs (x :: ys)

theorem free_exact (n : Nat) (t : VTy) (ids : List Int)
    (h : free_ty_metas_v n t = .ok ids) (q : Int) : q ∈ ids ↔ q ∈ metas t := by
  suffices Post (fun zs => q ∈ zs ↔ q ∈ metas t) (free_ty_metas_v n t) from this ids h
  cases n with
  | zero => exact stop
  | succ n =>
    simp only [free_ty_metas_v, reassoc]
    refine Post.bind (p := Tracks q False) ?_ ?_
    · cases n with
      | zero => exact stop
      | succ n =>
        cases n with
        | zero => exact stop
        | succ n =>
          cases n with
          | zero => exact stop
          | succ => exact ret ⟨by simp, fun _ => trivial⟩
    · intro a ha
      refine (collected q n t a ha).bind ?_
      rintro ⟨_, ⟨m, xs⟩, _⟩ hx
      simp only [Tracks, Seen, false_or] at hx
      cases n with
      | zero => exact stop
      | succ n =>
        cases n with
        | zero => exact stop
        | succ n =>
          simp only [pure_bind, seen_ids, Data.List.reverse]
          intro ys hy
          simpa only [List.not_mem_nil, or_false, hx.1] using backwards q n xs [] ys hy

end Collector
