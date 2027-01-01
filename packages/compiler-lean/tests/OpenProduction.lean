import OpenRows

open PrismExtract Prism.Tc Forest Unification Handler ClosedRows
open PrismExtract.Control.Solve MixedStorage
open PrismExtract.Solve hiding Subst Row

namespace OpenRows

variable {s t : Heap} {n m k : Nat} {σ : Subst}

-- A path from a type id cannot pass through the distinguished row root.
-- In particular, writing its residual preserves the entire type solution.
theorem keepPath (p : Find s i r d) (free : TailFree n s) (hr : r < n) :
    Find (assigned s n xs) i r d := by
  induction p with
  | here edge =>
    exact .here (by simp [assigned,write,Nat.ne_of_lt hr,edge])
  | @next i j _ _ edge _ ih =>
    have ne : i ≠ n := by
      rintro rfl
      rw [free] at edge
      contradiction
    exact .next (by simp [assigned,write,ne,edge]) (ih hr)

theorem keepValid (valid : Valid n s σ) (free : TailFree n s) :
    Valid n (assigned s n xs) σ := by
  refine ⟨?_,valid.outside⟩
  intro i hi
  obtain ⟨r,d,p,hr,h⟩ := valid.live i hi
  exact ⟨r,d,keepPath p free hr,hr,h⟩

def context (n : Nat) : Context := fun i => if i = n then .row else .ty

theorem sortedResult (valid : Valid n t σ) (mem : Image (n+1) t p)
    (tail : t n = .root (.RowSolved row)) : Sorted (context n) (n+1) t := by
  intro i hi
  by_cases eq : i = n
  · subst i; rw [tail]; simp [kind,context]
  have bound : i < n := by omega
  cases edge : t i with
  | root d =>
    have h := (valid.read bound (.here edge)).2
    cases d <;> simp [context,eq,kind,Answer] at *
  | parent j =>
    have lt := mem.2 _ _ hi edge
    exact ⟨lt,by simp [context,eq,Nat.ne_of_lt (Nat.lt_trans lt bound)]⟩

-- Type ids 0..n-1, then one fresh row tail n. The heap is existential
-- because eval_solve hides storage on return. The trace links that heap
-- to the actual requests and the page image witnesses descriptor sorts.
def client (n : Nat) (body : Run Unit) :=
  allocate n (.op2 .RowUnsolved fun _ => body)

def start (n : Nat) := write blank n (.root .RowUnsolved)

theorem initial : Valid n (start n) ⟨fun _ => none, fun _ => none⟩ := by
  refine ⟨?_,(Forest.fresh n).outside⟩
  intro i hi
  exact ⟨i,.TyUnsolved,.here (by simp [start,write,Nat.ne_of_lt hi,blank]),hi,
    by simp [Answer,applyTy]⟩

theorem production_open (ends : Ends n u v) (ls : Labels n xs as) (rs : Labels n ys bs)
    (ok : eval_solve k (merge_sol policy) (fun _ =>
      client n (unify_row m (.Row xs u) (.Row ys v))) = .ok ()) :
    ∃ t pages τ zs cs,
      Done (start n) (unify_row m (.Row xs u) (.Row ys v)) t () ∧
      Image (n+1) t pages ∧ Valid n t τ ∧ Sorted (context n) (n+1) t ∧
      t n = .root (.RowSolved (.Row zs .TailClosed)) ∧ Labels n zs cs ∧
      ∀ q, view τ q as ++ suffix u (view τ q cs) = view τ q bs ++ suffix v (view τ q cs) := by
  match k with
  | 0 | 1 => contradiction
  | k+2 =>
    rw [entry] at ok
    have base : Image 0 blank (.Page #[]) :=
      ⟨⟨.page,rfl,by intro i hi; omega⟩,by intros; omega⟩
    unfold client at ok
    obtain ⟨_,img,step⟩ := allocated base n ok
    rw [Nat.zero_add] at img
    obtain ⟨_,mem,done⟩ := freshStep img step
    have free : TailFree n (start n) := by simp [TailFree,start,write]
    have edges : Bounded n (start n) := by
      intro i j hi h
      simp [start,write,Nat.ne_of_lt hi,blank] at h
    have law := openSound (m := m) ends initial free edges ls rs
    obtain ⟨t,_,trace,image⟩ := implements (law.safe policy) mem done
    obtain ⟨mid,τ,zs,cs,valid,old,_,rfl,labels,eq⟩ := law.result t () trace
    have final := keepValid (xs := zs) valid old
    have tail : assigned mid n zs n = .root (.RowSolved (.Row zs .TailClosed)) := by
      simp [assigned,write]
    exact ⟨_,_,_,_,_,trace,image,final,sortedResult final image tail,tail,labels,eq⟩

theorem separate (sorted : Sorted (context n) (n+1) t) (hi : i < n)
    (ty : Find t i r d) (row : Find t n r e) : False :=
  disjoint sorted (by omega) (by omega) (by simp [context,Nat.ne_of_lt hi])
    (by simp [context]) ty row

end OpenRows
