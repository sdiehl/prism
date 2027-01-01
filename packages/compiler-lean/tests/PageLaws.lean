import UnifyLaws

open PrismExtract PrismExtract.Data.PagedArray Unification

namespace Paging

-- Partial correctness including the only permitted interruption.
def Ensures (P : α → Prop) (m : Run α) :=
  m = .error .exhausted ∨ ∃ a, m = .ok a ∧ P a

theorem success {P : α → Prop} {a : α} (h : P a) : Ensures P (.ok a) :=
  .inr ⟨a, rfl, h⟩
theorem exhausted {P : α → Prop} : Ensures P (.error .exhausted) := .inl rfl

theorem Ensures.bind {m : Run α} {f : α → Run β} {P : α → Prop} {Q : β → Prop}
    (h : Ensures P m) (k : ∀ a, P a → Ensures Q (f a)) : Ensures Q (m.bind f) := by
  rcases h with rfl | ⟨a, rfl, ha⟩
  · exact exhausted
  · exact k a ha

abbrev Tree := PagedArray
def size : Tree α → Int
  | .Page a => a.size
  | .Branch n _ _ => n

-- Child sizes need not be equal: the last child grows independently.
inductive Cell : Tree α → Nat → α → Prop where
  | leaf : i < 32 → xs[i]? = some a → Cell (.Page xs) i a
  | branch {d : Nat} : 0 < d → i < d * 32 → xs[i / d]? = some child →
      Cell child (i % d) a → Cell (.Branch n (↑d) xs) i a

def Dense (t : Tree α) (i : Nat) := ∀ k, k < i → ∃ a, Cell t k a

inductive Healthy : Tree α → Prop where
  | page : Healthy (.Page xs)
  | branch {d : Nat} : 0 < d → (∀ (j : Nat) (child : Tree α), xs[j]? = some child → Healthy child) →
      Healthy (.Branch n (↑d) xs)

structure Contents (t : Tree α) (n : Nat) (f : Nat → α) : Prop where
  healthy : Healthy t
  length : size t = n
  cells : ∀ i, i < n → Cell t i (f i)

variable {t : Tree α} {i j n d : Nat} {a b : α} {f : Nat → α}

theorem Contents.dense (h : Contents t n f) (hi : i ≤ n) : Dense t i :=
  fun k hk => ⟨_, h.cells k (by omega)⟩

theorem len (t : Tree α) (k : Nat) :
    Ensures (· = size t) (@paged_length α Solve.Sol k t) := by
  cases k with
  | zero => exact exhausted
  | succ => cases t <;> exact success rfl

theorem read (h : Cell t i a) (k : Nat) :
    Ensures (· = a) (@read_page α Solve.Sol k t i) := by
  induction h generalizing k with
  | leaf _ eq =>
    cases k with
    | zero => exact exhausted
    | succ =>
      simp [read_page, eq]
      exact success rfl
  | @branch i xs child _ _ d hd _ eq _ ih =>
    cases k with
    | zero => exact exhausted
    | succ k =>
      have nz : d ≠ 0 := by omega
      rw [read_page]
      simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod]
      simp [nz, pureBind, eq, -Int.natCast_ediv, -Int.natCast_emod]
      exact ih k

def edit (f : Nat → α) (i : Nat) (a : α) : Nat → α :=
  fun j => if i = j then a else f j

structure Updated (t : Tree α) (i : Nat) (a : α) (u : Tree α) : Prop where
  healthy : Healthy t → Healthy u
  length : ∀ {m : Nat}, size t = m → Dense t m → i ≤ m → size u = if (i : Int) = size t then size t + 1 else size t
  here : Cell u i a
  other : ∀ {j b}, i ≠ j → Cell t j b → Cell u j b

def singleton (a : α) : Tree α := .Page #[a]
theorem first (a : α) : Cell (singleton a) 0 a := .leaf (by decide) rfl

theorem grow (hd : 0 < d) (bound : ∀ {k b}, Cell t k b → k < d) (a : α) :
    Updated t d a (.Branch (↑d + 1) d #[t, singleton a]) := by
  constructor
  · intro old
    apply Healthy.branch hd
    rintro (_|_|j) child h
    · cases h; exact old
    · cases h; exact .page
    · simp at h
  · intro m sz dense le
    have eq : d = m := by
      by_cases lt : d < m
      · obtain ⟨_, h⟩ := dense d lt
        have := bound h
        omega
      · omega
    rw [sz, eq]; simp [size]
  · refine .branch hd (by omega) (child := singleton a) ?_ ?_
    · rw [Nat.div_self hd]; rfl
    · rw [Nat.mod_self]; exact first a
  · intro j b _ cell
    have lt := bound cell
    refine .branch hd (by omega) (child := t) ?_ ?_
    · rw [Nat.div_eq_of_lt lt]; rfl
    · rwa [Nat.mod_eq_of_lt lt]

theorem prev (hd : 0 < d) (h : Dense (.Branch n' (↑d) xs : Tree α) i)
    (k : Nat) (hk : k < i % d) :
    ∃ child a, xs[i / d]? = some child ∧ Cell child k a := by
  have eq := Nat.mod_add_div i d
  obtain ⟨a, c⟩ := h (k + d * (i / d)) (by omega)
  cases c with
  | branch _ _ p ch =>
    have lt := Nat.lt_trans hk (Nat.mod_lt i hd)
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt lt, Nat.zero_add] at p
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at ch
    exact ⟨_, a, p, ch⟩

theorem prevPage (hd : 0 < d) (h : Dense (.Branch n' (↑d) xs : Tree α) i) :
    i / d ≤ xs.size := by
  by_cases z : i = 0
  · simp [z]
  obtain ⟨_, c⟩ := h (i - 1) (by omega)
  cases c with
  | branch _ _ p _ =>
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp p
    have z := (Nat.div_lt_iff_lt_mul hd).mp lt
    have := (Nat.div_lt_iff_lt_mul hd).mpr
      (show i < (xs.size + 1) * d by rw [Nat.add_mul, Nat.one_mul]; omega)
    omega

theorem replaceChild (hd : 0 < d) (lt : i < d * 32) (atPage : xs[i / d]? = some child)
    (hu : Updated child (i % d) a u) (n : Int) (ok : i / d < xs.size) :
    Updated (.Branch n (↑d) xs) i a
      (.Branch (if (i : Int) = n then n + 1 else n) d (xs.set (i / d) u ok)) := by
  constructor
  · intro old
    cases old with
    | branch _ all =>
      apply Healthy.branch hd
      intro j child h
      rw [Array.getElem?_set] at h
      split at h
      · cases h; exact hu.healthy (all _ _ atPage)
      · exact all _ _ h
  · intros; rfl
  · exact .branch hd lt (by rw [Array.getElem?_set, ite_eq_left rfl]) hu.here
  · intro j b ne c
    cases c with
    | branch _ hj p hb =>
      by_cases eq : i / d = j / d
      · rw [← eq] at p
        rw [atPage] at p
        cases p
        refine .branch hd hj (child := u) (by simp [eq]) (hu.other ?_ hb)
        have mi := Nat.mod_add_div i d
        have mj := Nat.mod_add_div j d
        rw [eq] at mi
        omega
      · exact .branch hd hj (by simpa [Array.getElem?_set, ne, eq] using p) hb

theorem appendChild (hd : 0 < d) (lt : i < d * 32) (endAt : i / d = xs.size)
    (dense : Dense (.Branch n' (↑d) xs : Tree α) i) (a : α) :
    Updated (.Branch n' (↑d) xs) i a
      (.Branch (if (i : Int) = n' then n' + 1 else n') d (xs.push (singleton a))) := by
  have edge : i % d = 0 := by
    by_cases h : 0 < i % d
    · obtain ⟨_, _, p, _⟩ := prev hd dense 0 h
      simp [endAt] at p
    · omega
  constructor
  · intro old
    cases old with
    | branch _ all =>
      apply Healthy.branch hd
      intro j child h
      rw [Array.getElem?_push] at h
      split at h
      · cases h; exact .page
      · exact all _ _ h
  · intros; rfl
  · refine .branch hd lt (child := singleton a) (by simp [endAt]) ?_
    rw [edge]; exact first a
  · intro j b _ c
    cases c with
    | branch _ hj p hb =>
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp p
      exact .branch hd hj (by rw [Array.getElem?_push, ite_eq_right (by omega)]; exact p) hb

theorem leafWrite (xs : Array α) (lt : i < 32) (a : α) (le : i ≤ xs.size) :
    Updated (.Page xs) i a (.Page (if h : i < xs.size then xs.set i a h else xs.push a)) := by
  split
  · rename_i h
    refine ⟨fun _ => .page, ?_, .leaf lt (by simp), ?_⟩
    · intros; rw [ite_eq_right (by simp only [size]; omega)]; simp [size]
    · intro j b ne c
      cases c with | leaf hj p => exact .leaf hj (by rw [Array.getElem?_set, ite_eq_right ne]; exact p)
  · have e : i = xs.size := by omega
    subst i
    refine ⟨fun _ => .page, ?_, .leaf lt (by simp), ?_⟩
    · intros; simp [size]
    · intro j b ne c
      cases c with | leaf hj p => exact .leaf hj (by rw [Array.getElem?_push, ite_eq_right (Ne.symm ne)]; exact p)

private theorem expandPage (hd : 0 < d) (bound : ∀ {k b}, Cell t k b → k < d) (a : α)
    (m : Nat) :
    Ensures (Updated t d a)
      ((@PrismExtract.array_of_list _ Solve.Sol m [t, singleton a]).bind
          (fun u => .ok (.Branch (↑d + 1) d u))) := by
  match m with
  | 0 | 1 | 2 | 3 => exact exhausted
  | _+4 => exact success (grow hd bound a)

set_option maxHeartbeats 1000000 in
theorem write (ok : Healthy t) (dense : Dense t i) (a : α) (fuel : Nat) :
    Ensures (Updated t i a) (@write_page α Solve.Sol fuel t i a) := by
  induction fuel generalizing t i with
  | zero => exact exhausted
  | succ m ih =>
    cases m with
    | zero => exact exhausted
    | succ m =>
      cases m with
      | zero => cases t <;> exact exhausted
      | succ k =>
        cases ok with
        | @page xs =>
          have bounds : i ≤ 32 ∧ i ≤ xs.size := by
            by_cases z : i = 0
            · omega
            obtain ⟨_, c⟩ := dense (i - 1) (by omega)
            cases c with
            | leaf lt p =>
              obtain ⟨_, _⟩ := Array.getElem?_eq_some_iff.mp p
              omega
          simp [write_page, capacity, page_width, pureBind, -Int.natCast_ediv]
          split
          · have e : i = 32 := by omega
            subst i
            exact expandPage (by decide : 0 < 32) (by intro _ _ c; cases c; assumption) a _
          · have h := leafWrite xs (by omega : i < 32) a bounds.2
            split
            · rw [dite_eq_right (by omega : ¬i < xs.size)] at h
              exact success h
            · have lt : i < xs.size := by omega
              rw [dite_eq_left lt] at h
              simp only [dite_eq_left lt]
              exact success h
        | @branch xs n d hd all =>
          have limit : i ≤ d * 32 := by
            by_cases z : i = 0
            · omega
            obtain ⟨_, c⟩ := dense (i - 1) (by omega)
            cases c; omega
          have nz : d ≠ 0 := by omega
          rw [write_page]
          simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod]
          simp [capacity, page_width, nz, pureBind, -Int.natCast_ediv, -Int.natCast_emod]
          split
          · have e : i = d * 32 := by omega
            subst i
            have g := expandPage (by omega : 0 < d * 32)
              (t := .Branch n d xs) (by intro _ _ c; cases c; assumption) a (k+2)
            simpa [singleton] using g
          · have lt : i < d * 32 := by omega
            have le := prevPage hd dense
            rw [show (if (i : Int) = n then ( «#Run».ok (n+1) : Run Int) else .ok n) =
              .ok (if (i : Int) = n then n+1 else n) by split <;> rfl, pureBind]
            by_cases e : i / d = xs.size
            · rw [ite_eq_left (by omega)]
              exact success (appendChild hd lt e dense a)
            · have l : i / d < xs.size := by omega
              have item : xs[i / d]? = some xs[i / d] := Array.getElem?_eq_getElem l
              have sub : Dense xs[i / d] (i % d) := by
                intro j hj
                obtain ⟨_, b, p, hb⟩ := prev hd dense j hj
                rw [item] at p
                cases p
                exact ⟨b, hb⟩
              have ne : (↑(i / d) : Int) ≠ ↑xs.size := by omega
              have pos : ¬(↑(i / d) : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
              simp only [ite_eq_right ne, ite_eq_right pos, item, pureBind, dite_eq_left l]
              exact (ih (all _ _ item) sub).bind fun _ hu =>
                success (replaceChild hd lt item hu n l)

theorem get (h : Contents t n f) (i k : Nat) :
    Ensures (· = if i < n then some (f i) else none) (@paged_get α Solve.Sol k t i) := by
  match k with
  | 0 => exact exhausted
  | k+1 =>
    simp only [paged_get, pureBind, decide_eq_true_eq, ite_eq_right (show ¬(i : Int) < 0 by omega)]
    rcases len (α := α) t k with l | ⟨_, l, rfl⟩
    · rw [l]; exact exhausted
    rw [l, h.length, pureBind, pureBind]
    by_cases lt : i < n
    · rw [ite_eq_left lt, ite_eq_right (by simp; omega)]
      exact (read (h.cells i lt) k).bind fun _ e => success (congrArg some e)
    · rw [ite_eq_right lt, ite_eq_left (by simp; omega)]; exact success rfl

theorem push (h : Contents t n f) (a : α) (k : Nat) :
    Ensures (fun u => Contents u (n+1) (edit f n a)) (@paged_push α Solve.Sol k t a) := by
  cases k with
  | zero => exact exhausted
  | succ k =>
    rw [paged_push]
    refine (len t k).bind ?_
    rintro _ rfl
    rw [h.length]
    rcases write h.healthy (h.dense (Nat.le_refl n)) a k with e | ⟨u, e, hu⟩
    · rw [e]; exact exhausted
    rw [e]
    apply success
    refine ⟨hu.healthy h.healthy, ?_, ?_⟩
    · rw [hu.length h.length (h.dense (Nat.le_refl n)) (Nat.le_refl n), h.length]
      simp
    · intro j hj
      unfold edit
      split
      · subst j; exact hu.here
      · rename_i ne; exact hu.other ne (h.cells _ (by omega))

theorem set (h : Contents t n f) (i : Nat) (a : α) (k : Nat) :
    Ensures (fun u => Contents u n (edit f i a)) (@paged_set α Solve.Sol k t i a) := by
  match k with
  | 0 => exact exhausted
  | k+1 =>
    simp only [paged_set, pureBind, decide_eq_true_eq, ite_eq_right (show ¬(i : Int) < 0 by omega)]
    rcases len t k with l | ⟨_, l, rfl⟩
    · rw [l]; exact exhausted
    rw [l, h.length, pureBind, pureBind]
    by_cases lt : i < n
    · rw [ite_eq_right (by simp; omega)]
      rcases write h.healthy (h.dense (Nat.le_of_lt lt)) a k with e | ⟨u, e, hu⟩
      · rw [e]; exact exhausted
      rw [e]
      apply success
      refine ⟨hu.healthy h.healthy, ?_, ?_⟩
      · rw [hu.length h.length (h.dense (Nat.le_refl n)) (Nat.le_of_lt lt), h.length,
          ite_eq_right (by omega)]
      · intro j hj
        unfold edit
        split
        · subst j; exact hu.here
        · rename_i ne; exact hu.other ne (h.cells _ hj)
    · rw [ite_eq_left (by simp; omega)]
      refine success ⟨h.healthy, h.length, ?_⟩
      intro j hj
      rw [edit, ite_eq_right (by omega)]
      exact h.cells _ hj

theorem persistent (h : Contents t n f) (i j : Nat) (a : α) (k fuel : Nat)
    (hu : @paged_set α Solve.Sol k t i a = .ok u) :
    Ensures (· = if j < n then some (f j) else none) (@paged_get α Solve.Sol fuel t j) ∧
    Ensures (· = if j < n then some (edit f i a j) else none) (@paged_get α Solve.Sol fuel u j) := by
  rcases set h i a k with e | ⟨_, e, hv⟩
  · rw [hu] at e; contradiction
  rw [hu] at e
  cases e
  exact ⟨get h j fuel, get hv j fuel⟩

theorem negative (t : Tree α) (i : Int) (hi : i < 0) (a : α) (fuel : Nat) :
    @paged_get α Solve.Sol (fuel+1) t i = .ok none ∧
    @paged_set α Solve.Sol (fuel+1) t i a = .ok t := by
  simp only [paged_get, paged_set, pureBind, decide_eq_true_eq, hi, ↓reduceIte, and_self]

end Paging
