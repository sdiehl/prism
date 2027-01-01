import HandlerProof

open PrismExtract PrismExtract.Control.Solve PrismExtract.Solve Forest Unification Handler

namespace MixedStorage

-- Only the allocated prefix of the sort environment is meaningful.
-- It grows when a fresh request returns the next key.
abbrev Context := Nat → Kind
def extend (Γ : Context) (n : Nat) (d : Sol) : Context :=
  fun i => if i = n then kind d else Γ i

def Sorted (Γ : Context) (n : Nat) (s : Heap) :=
  ∀ i, i < n → match s i with
    | .root d => kind d = Γ i
    | .parent j => j < i ∧ Γ j = Γ i

section
variable {Γ : Context} {n i j k m : Nat} {s : Heap} {d e : Sol}

theorem Sorted.live (h : Sorted Γ n s) (hi : i < n) :
    ∃ r d, Find s i r d ∧ r < n ∧ Γ r = Γ i ∧ kind d = Γ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have atI := h i hi
    cases edge : s i with
    | root d =>
      rw [edge] at atI
      exact ⟨i,d,.here edge,hi,rfl,atI⟩
    | parent j =>
      rw [edge] at atI
      obtain ⟨lt,eq⟩ := atI
      obtain ⟨r,d,path,hr,a,b⟩ := ih j lt (Nat.lt_trans lt hi)
      exact ⟨r,d,.next edge path,hr,a.trans eq,b.trans eq⟩

theorem Sorted.grow (h : Sorted Γ n s) (d : Sol) :
    Sorted (extend Γ n d) (n+1) (write s n (.root d)) := by
  intro i hi
  by_cases same : i = n
  · subst i; simp [extend,write]
  have old := h i (by omega)
  simp only [write, ite_eq_right same]
  cases slot : s i <;> rw [slot] at old
  · simpa only [extend, ite_eq_right same] using old
  · obtain ⟨lt,eq⟩ := old
    exact ⟨lt, by simp [extend,same,Nat.ne_of_lt (Nat.lt_trans lt (by omega : i < n)),eq]⟩

theorem Sorted.set (h : Sorted Γ n s) (eq : kind d = Γ i) :
    Sorted Γ n (write s i (.root d)) := by
  intro j hj
  by_cases same : j = i
  · subst j; simpa [write] using eq
  · simpa only [write, ite_eq_right same] using h j hj

theorem merged (a : kind d = g) (b : kind e = g)
    (ok : @merge_sol Sol m d e = .ok v) : kind v = g := by
  cases m with
  | zero => contradiction
  | succ => cases d <;> cases ok <;> assumption

theorem Sorted.link (h : Sorted Γ n s) (ne : i ≠ j) (same : Γ i = Γ j)
    (eq : kind d = Γ i) : Sorted Γ n (join s i j d) := by
  have lo : Γ (min i j) = Γ i := by
    rcases Nat.le_total i j with le | le
    · simp [Nat.min_eq_left le]
    · simp [Nat.min_eq_right le,same]
  have hi : Γ (Max.max i j) = Γ i := by
    rcases Nat.le_total i j with le | le
    · simp [Nat.max_eq_right le,same]
    · simp [Nat.max_eq_left le]
  intro x hx
  unfold join
  by_cases top : x = Max.max i j
  · subst x
    simp only [write]
    exact ⟨by omega,lo.trans hi.symm⟩
  · simpa only [write, ite_eq_right top] using (h.set (eq.trans lo.symm) x hx)

end

-- A client may branch on reads. It must handle every reply of the
-- declared sort. No assumption about the physical slots or union order.
inductive Client : Context → Nat → Run α → Prop where
  | ok : Client Γ n (.ok a)
  | stop : Client Γ n (.error err)
  | abort : Client Γ n (.op4 err)
  | fresh : Client (extend Γ n d) (n+1) (next ↑n) → Client Γ n (.op2 d next)
  | read : i < n → (∀ r d, r < n → Γ r = Γ i → kind d = Γ i →
      Client Γ n (next (some (↑r,d)))) → Client Γ n (.op1 ↑i next)
  | set : i < n → kind d = Γ i → Client Γ n (next ()) → Client Γ n (.op0 ↑i d next)
  | union : i < n → j < n → Γ i = Γ j → Client Γ n (next ()) →
      Client Γ n (.op3 ↑i ↑j next)

-- Record the actual replies, stores and allocations on a successful run.
-- Every read must see a root of its own sort even after aliasing.
inductive Trace : Context → Nat → Heap → Run α → Context → Nat → Heap → α → Prop where
  | ok : Trace Γ n s (.ok a) Γ n s a
  | fresh : Trace (extend Γ n d) (n+1) (write s n (.root d)) (next ↑n) Δ l t a →
      Trace Γ n s (.op2 d next) Δ l t a
  | read : Find s i r d → kind d = Γ i →
      Trace Γ n s (next (some (↑r,d))) Δ l t a → Trace Γ n s (.op1 ↑i next) Δ l t a
  | set : Find s i r e → Trace Γ n (write s r (.root d)) (next ()) Δ l t a →
      Trace Γ n s (.op0 ↑i d next) Δ l t a
  | same : Find s i r d → Find s j r d → Trace Γ n s (next ()) Δ l t a →
      Trace Γ n s (.op3 ↑i ↑j next) Δ l t a
  | union : Find s i r d → Find s j u e → r ≠ u →
      (if r < u then @merge_sol Sol m d e else @merge_sol Sol m e d) = .ok v →
      Trace Γ n (join s r u v) (next ()) Δ l t a → Trace Γ n s (.op3 ↑i ↑j next) Δ l t a

variable {Γ : Context} {n k m : Nat} {s : Heap}

theorem refinement (client : Client Γ n prog) (heap : Sorted Γ n s) (img : Image n s p)
    (ok : run k (merge_sol m) p prog = .ok a) :
    ∃ Δ l t q, Trace Γ n s prog Δ l t a ∧ Sorted Δ l t ∧ Image l t q := by
  induction client generalizing s p with
  | stop | abort => contradiction
  | ok => cases ok; exact ⟨_,_,_,_,.ok,heap,img⟩
  | fresh _ ih =>
    obtain ⟨_,image,done⟩ := freshStep img ok
    obtain ⟨_,_,_,_,trace,mem⟩ := ih (heap.grow _) image done
    exact ⟨_,_,_,_,.fresh trace,mem⟩
  | read hi _ ih =>
    obtain ⟨_,_,path,hr,e,b⟩ := heap.live hi
    obtain ⟨_,_,_,_,trace,mem⟩ := ih _ _ hr e b heap img (readStep img hi path ok)
    exact ⟨_,_,_,_,.read path b trace,mem⟩
  | set hi sort _ ih =>
    obtain ⟨_,_,path,_,e,_⟩ := heap.live hi
    obtain ⟨_,image,done⟩ := setStep img hi path ok
    obtain ⟨_,_,_,_,trace,mem⟩ := ih (heap.set (sort.trans e.symm)) image done
    exact ⟨_,_,_,_,.set path trace,mem⟩
  | union hi hj sorts _ ih =>
    obtain ⟨r,d,px,hr,rx,dx⟩ := heap.live hi
    obtain ⟨u,e,py,hu,uy,ey⟩ := heap.live hj
    have step := unionLoads img hi hj px py ok
    by_cases same : r = u
    · subst u
      have eq := px.root.symm.trans py.root
      cases eq
      simp only [combine, BEq.rfl, ↓reduceIte, pureBind] at step
      obtain ⟨_,_,_,_,trace,mem⟩ := ih heap img step
      exact ⟨_,_,_,_,.same px py trace,mem⟩
    · obtain ⟨v,_,merge,image,done⟩ := unionStep img hr hu same step
      have both := rx.trans (sorts.trans uy.symm)
      have x := dx.trans rx.symm
      have y := ey.trans (uy.symm.trans both.symm)
      have sort : kind v = kind d := by
        rw [x]
        split at merge
        · exact merged x y merge
        · exact merged y x merge
      obtain ⟨_,_,_,_,trace,mem⟩ := ih (heap.link same both (sort.trans x)) image done
      exact ⟨_,_,_,_,.union px py same merge trace,mem⟩

def empty : Context := fun _ => .ty

theorem production (client : Client empty 0 prog)
    (ok : eval_solve k (merge_sol m) (fun _ => prog) = .ok a) :
    ∃ Δ l t q, Trace empty 0 blank prog Δ l t a ∧ Sorted Δ l t ∧ Image l t q := by
  match k with
  | 0 | 1 => contradiction
  | k+2 =>
    rw [entry] at ok
    exact refinement client (by intro i hi; omega)
      ⟨⟨.page, rfl, by intro i hi; omega⟩, by intros; omega⟩ ok

-- A row root can never be reached from a type id, including via aliases.
theorem disjoint (h : Sorted Γ n s) (hi : i < n) (hj : j < n)
    (a : Γ i = .ty) (b : Γ j = .row) (p : Find s i r d) (q : Find s j r e) : False := by
  obtain ⟨_,_,px,_,x,_⟩ := h.live hi
  obtain ⟨_,_,py,_,y,_⟩ := h.live hj
  obtain ⟨rfl,_⟩ := px.unique p
  obtain ⟨rfl,_⟩ := py.unique q
  have impossible := (x.trans a).symm.trans (y.trans b)
  contradiction

private def mixed : Run (Option (Int × Sol)) :=
  .op2 .TyUnsolved fun i =>
  .op0 i (.TySolved .VBool) fun _ =>
  .op2 .RowUnsolved fun r =>
  .op1 i fun _ =>
  .op2 .RowUnsolved fun u =>
  .op3 u r fun _ =>
  .op0 r (.RowSolved (.Row [] .TailClosed)) fun _ =>
  .op1 u .ok

example : Client empty 0 mixed := by
  refine .fresh (.set (i := 0) (by decide) rfl (.fresh (.read (i := 0) (by decide) ?_)))
  intros
  exact .fresh (.union (i := 2) (j := 1) (by decide) (by decide) rfl
    (.set (i := 1) (by decide) rfl (.read (i := 2) (by decide) (by intros; exact .ok))))

example : eval_solve 32 (merge_sol 32) (fun _ => mixed) =
    .ok (some (1,.RowSolved (.Row [] .TailClosed))) := by rfl

-- The raw handler permits untyped requests. The client discipline must
-- exclude cross-sort unions rather than relying on the merge policy.
example : ¬ Client (extend empty 1 .RowUnsolved) 2
    (.op3 0 1 (fun _ => .ok ())) := by
  intro bad
  cases bad with
  | union _ _ eq => contradiction

end MixedStorage
