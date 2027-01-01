import NoReturn

open PrismExtract PrismExtract.Data.PagedArray PrismExtract.Control.Solve
open PrismExtract.Solve Forest Unification Paging

namespace MixedStorage

inductive Kind where | ty | row

def kind : Sol → Kind
  | .TySolved _ | .TyUnsolved => .ty
  | .RowSolved _ | .RowUnsolved => .row

end MixedStorage

open MixedStorage

namespace Handler

-- Give the two nested folds names so we can reason at each request.
-- 'entry' checks their definition against the freshly extracted handler.
abbrev Policy := Sol → Sol → Run Sol
def load : Run Pages := .op5 () .ok
def store (p : Pages) : Run Unit := .op6 p .ok
def lookup (k : Nat) (i : Int) : Run (Option (Int × Sol)) :=
  load.bind fun p => find_slot k p i
def put (k : Nat) (i : Int) (v : «@Slot» Sol) : Run Unit :=
  (load.bind fun p => paged_set k p i v).bind store

def combine (k : Nat) (f : Policy) (l r : Option (Int × Sol)) : Run Unit :=
  match l with
  | none => .ok ()
  | some (i, a) => match r with
    | none => .ok ()
    | some (j, b) =>
      «#Run».bind (if i == j then .ok false else .ok true) fun flag => if flag then
        «#Run».bind (if decide (i < j) then .ok (i,j,a,b) else .ok (j,i,b,a))
          fun (x,y,u,v) => (f u v).bind fun d =>
            (put k x (.Root d)).bind fun _ => put k y (.Parent x)
      else .ok ()

def ops (k : Nat) (f : Policy) : «#Arms» Sol α where
  op1 i next := (lookup k i).bind next
  op0 i d next :=
    (((lookup k i).bind fun r => match r with
      | none => .ok ()
      | some p => put k p.1 (.Root d)).bind fun _ => .ok ()).bind next
  op2 d next :=
    ((load.bind fun p => paged_length k p).bind fun i =>
      ((load.bind fun p => paged_push k p (.Root d)).bind store).bind fun _ => .ok i).bind next
  op3 i j next :=
    (((lookup k i).bind fun a => (lookup k j).bind fun b => .ok (a,b)).bind
      fun p => combine k f p.1 p.2).bind (fun _ => .ok ()) |>.bind next

def lower (k : Nat) (f : Policy) (m : Run α) : Run α := m.fold .ok (ops k f)

def execute (p : Pages) (m : Run α) : Run α :=
  (m.fold (fun a => .ok (fun _ : Pages => .ok a)) {
    op5 := fun _ resume => .ok fun xs => (resume xs).bind fun cont => cont xs
    op6 := fun xs resume => .ok fun _ => (resume ()).bind fun cont => cont xs
  }).bind fun cont => cont p

def run (k : Nat) (f : Policy) (p : Pages) (m : Run α) := execute p (lower k f m)

set_option maxHeartbeats 1000000 in
theorem entry (k : Nat) (f : Policy) (m : Run α) :
    eval_solve (k+2) f (fun _ => m) = run (k+1) f (.Page #[]) m := by
  simp only [eval_solve, run, lower, execute, paged_empty, pureBind]
  congr 3
  unfold ops
  congr 1

  · funext i d next
    congr 3
    funext item
    cases item <;> rfl
  · funext i j next
    congr 3
    funext p
    rcases p with ⟨(_|⟨_, _⟩), (_|⟨_, _⟩)⟩ <;> rfl

section
variable {k n i j r u : Nat} {s t : Heap} {p p' : Pages} {f : Policy}
  {d e : Sol} {a : α}

def Image (n : Nat) (s : Heap) (p : Pages) :=
  Contents p n (fun i => encode (s i)) ∧
  (∀ i j, i < n → s i = .parent j → j < i)

theorem Image.backed (h : Image n s p) : Backed n s p := by
  constructor
  · intro i j hi edge
    exact Nat.lt_trans (h.2 i j hi edge) hi
  · intro i hi m
    rcases Paging.get h.1 i m with stop | ⟨_, ok, eq⟩
    · exact .inr stop
    · rw [ite_eq_left hi] at eq
      exact .inl (by rw [ok, eq])

theorem Image.rootIn (h : Image n s p) (hi : i < n) (path : Find s i r d) : r < n := by
  induction path with
  | here => exact hi
  | next e _ ih => exact ih (h.backed.bounded _ _ hi e)

theorem Image.set (h : Image n s p) (_hi : i < n) (v : Slot)
    (bound : ∀ j, v = .parent j → j < i) :
    Ensures (Image n (Forest.write s i v)) (@paged_set _ Sol k p i (encode v)) := by
  rcases Paging.set h.1 i (encode v) k with stop | ⟨p', ok, data⟩
  · exact .inl stop
  refine .inr ⟨p', ok, ?_, ?_⟩
  · have eq : (fun j => encode (Forest.write s i v j)) =
        edit (fun j => encode (s j)) i (encode v) := by
      funext j
      by_cases e : i = j <;> simp [Forest.write, edit, e, Ne.symm]
    rwa [eq]
  · intro x y hx edge
    unfold Forest.write at edge
    split at edge
    · subst x; exact bound _ edge
    · exact h.2 _ _ hx edge

theorem Image.allocate (h : Image n s p) (d : Sol) :
    Ensures (Image (n+1) (Forest.write s n (.root d))) (@paged_push _ Sol k p (.Root d)) := by
  rcases Paging.push h.1 (.Root d) k with stop | ⟨p', ok, data⟩
  · exact .inl stop
  refine .inr ⟨p', ok, ?_, ?_⟩
  · have eq : (fun j => encode (Forest.write s n (.root d) j)) =
        edit (fun j => encode (s j)) n (.Root d) := by
      funext j
      by_cases e : n = j <;> simp [Forest.write, edit, e, Ne.symm, encode]
    rwa [eq]
  · intro x y hx edge
    unfold Forest.write at edge
    split at edge
    · contradiction
    · exact h.2 _ _ (by omega) edge

theorem readStep (h : Image n s p) (hi : i < n) (path : Find s i r d)
    {next : Option (Int × Sol) → Run α}
    (done : run k f p (.op1 i next) = .ok a) :
    run k f p (next (some (r, d))) = .ok a := by
  change execute p ((find_slot k p i).bind (fun x => lower k f (next x))) = _ at done
  rcases lookup_refines h.backed hi path k with ok | stop
  · rw [ok] at done; exact done
  · rw [stop] at done; contradiction

theorem setStep (h : Image n s p) (hi : i < n) (path : Find s i r d)
    {next : Unit → Run α} (done : run k f p (.op0 i e next) = .ok a) :
    ∃ q, Image n (Forest.write s r (.root e)) q ∧ run k f q (next ()) = .ok a := by
  change execute p ((((find_slot k p i).bind fun v => match v with
      | none => .ok ()
      | some pair => put k pair.1 (.Root e)).bind fun _ => .ok ()).bind
        fun x => lower k f (next x)) = _ at done
  rcases lookup_refines h.backed hi path k with ok | stop
  · rw [ok] at done
    change execute p ((((paged_set k p (↑r) (encode (.root e))).bind store).bind fun _ => .ok ()).bind
        fun x => lower k f (next x)) = _ at done
    rcases h.set (k := k) (h.rootIn hi path) (.root e) (by intros; contradiction)
        with stop | ⟨q, ok, hq⟩
    · rw [stop] at done; contradiction
    · rw [ok] at done; exact ⟨q, hq, done⟩
  · rw [stop] at done; contradiction

theorem freshStep (h : Image n s p) {next : Int → Run α}
    (done : run k f p (.op2 d next) = .ok a) :
    ∃ q, Image (n+1) (Forest.write s n (.root d)) q ∧ run k f q (next n) = .ok a := by
  change execute p (((paged_length k p).bind fun i =>
      ((load.bind fun q => paged_push k q (.Root d)).bind store).bind fun _ => .ok i).bind
      fun x => lower k f (next x)) = _ at done
  rcases len p k with stop | ⟨_, ok, rfl⟩
  · rw [stop] at done; contradiction
  rw [ok, h.1.length] at done
  change execute p ((((paged_push k p (.Root d)).bind store).bind fun _ => .ok (↑n : Int)).bind
      fun x => lower k f (next x)) = _ at done
  rcases h.allocate (k := k) d with stop | ⟨q, ok, hq⟩
  · rw [stop] at done; contradiction
  · rw [ok] at done; exact ⟨q, hq, done⟩

def finish (p : Pages) (m : Run Unit) (next : Run α) :=
  execute p ((m.bind fun _ => .ok ()).bind fun _ => next)

theorem unionStores (h : Image n s p) (hi : i < j) (hj : j < n) {next : Run α}
    (done : finish p ((put k i (.Root d)).bind fun _ => put k j (.Parent i)) next = .ok a) :
    ∃ q, Image n (join s i j d) q ∧ execute q next = .ok a := by
  change finish p (((paged_set k p i (encode (.root d))).bind store).bind
    fun _ => put k j (.Parent i)) next = _ at done
  rcases h.set (k := k) (Nat.lt_trans hi hj) (.root d) (by intros; contradiction)
    with stop | ⟨q, ok, hq⟩
  · rw [stop] at done; contradiction
  rw [ok] at done
  change finish q ((paged_set k q j (encode (.parent i))).bind store) next = _ at done
  rcases hq.set (k := k) hj (.parent i) (by intro l e; cases e; exact hi)
    with stop | ⟨w, ok, hw⟩
  · rw [stop] at done; contradiction
  rw [ok] at done
  simp only [join, Nat.min_eq_left (Nat.le_of_lt hi), Nat.max_eq_right (Nat.le_of_lt hi)]
  exact ⟨w, hw, done⟩

theorem unionLoads (h : Image n s p) (hi : i < n) (hj : j < n)
    (px : Find s i r d) (py : Find s j u e) {next : Unit → Run α}
    (done : run k f p (.op3 i j next) = .ok a) :
    finish p (combine k f (some (r,d)) (some (u,e))) (lower k f (next ())) = .ok a := by
  change finish p (((find_slot k p i).bind fun l => (lookup k j).bind fun m =>
    .ok (l,m)).bind fun pair => combine k f pair.1 pair.2) (lower k f (next ())) = _ at done
  rcases lookup_refines h.backed hi px k with ok | stop
  · rw [ok] at done
    change finish p (((find_slot k p j).bind fun m => .ok (some (↑r,d),m)).bind
      fun pair => combine k f pair.1 pair.2) (lower k f (next ())) = _ at done
    rcases lookup_refines h.backed hj py k with ok | stop
    · rw [ok] at done; exact done
    · rw [stop] at done; contradiction
  · rw [stop] at done; contradiction

end

theorem Never.lowered {m : Run α} (h : Never m) : Never (lower k f m) := by
  induction m with
  | ok => exact h
  | error | op4 => trivial
  | op5 | op6 => rename_i ih; exact fun x => ih x (h x)
  | _ =>
    rename_i ih
    simp only [lower, «#Run».fold, ops]
    apply branches
    exact fun x => ih x (h x)

theorem Never.executed {m : Run α} (h : Never m) : Never (execute p m) := by
  unfold execute
  refine through (P := fun c => ∀ q, Never (c q)) ?_ (fun _ e => e p)
  induction m with
  | ok => exact False.elim h
  | error | op4 => trivial
  | op5 | op6 =>
    rename_i ih
    simp only [«#Run».fold, AllLeaves]
    intro q
    apply through (ih _ (h _))
    exact fun _ e => e _
  | _ => rename_i ih; exact fun x => ih x (h x)

-- Returning paths use allocated keys, write descriptors of the same
-- sort and link only roots of the same sort. Failure remains possible.
inductive Scoped (n : Nat) (fuel : Nat) : Heap → Run α → Prop where
  | dead : Never m → Scoped n fuel s m
  | ok : Scoped n fuel s (.ok a)
  | stop : Scoped n fuel s (.error err)
  | abort : Scoped n fuel s (.op4 err)
  | read : i < n → Find s i r d → Scoped n fuel s (next (some (↑r,d))) →
      Scoped n fuel s (.op1 i next)
  | set : i < n → Find s i r d → kind e = kind d →
      Scoped n fuel (Forest.write s r (.root e)) (next ()) →
      Scoped n fuel s (.op0 i e next)
  | same : i < n → j < n → Find s i r d → Find s j r d → Scoped n fuel s (next ()) →
      Scoped n fuel s (.op3 i j next)
  | union : i < n → j < n → Find s i r d → Find s j u e → r ≠ u → kind d = kind e →
      (∀ v, (if r < u then @merge_sol Sol fuel d e else @merge_sol Sol fuel e d) = .ok v →
        Scoped n fuel (join s r u v) (next ())) → Scoped n fuel s (.op3 i j next)

variable {k n i j r u : Nat} {s t : Heap} {p p' : Pages} {f : Policy}
  {d e : Sol} {a : α}

theorem unionStep (h : Image n s p) (hr : r < n) (hu : u < n) (ne : r ≠ u)
    {m : Nat} {next : Run α}
    (done : finish p (combine k (@merge_sol Sol m) (some (r,d)) (some (u,e))) next = .ok a) :
    ∃ v q, (if r < u then @merge_sol Sol m d e else @merge_sol Sol m e d) = .ok v ∧
      Image n (join s r u v) q ∧ execute q next = .ok a := by
  have diff : ((r : Int) == (u : Int)) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [combine, diff, Bool.false_eq_true, ↓reduceIte, pureBind, decide_eq_true_eq] at done
  split at done
  · rename_i lt
    have l : r < u := by omega
    rw [ite_eq_left l]
    cases m with
    | zero => contradiction
    | succ m =>
      cases d <;> exact ⟨_, _, rfl, unionStores h l hu done |>.choose_spec⟩
  · rename_i ge
    have l : u < r := by omega
    rw [ite_eq_right (by omega : ¬ r < u)]
    have flip : ∀ d, join s r u d = join s u r d := fun _ => by
      simp only [join, Nat.min_comm r u, Nat.max_comm r u]
    simp only [flip]
    cases m with
    | zero => contradiction
    | succ m =>
      cases e <;> exact ⟨_, _, rfl, unionStores h l hr done |>.choose_spec⟩

theorem implements {m : Nat} {prog : Run α} (safe : Scoped n m s prog)
    (image : Image n s p) (ok : run k (merge_sol m) p prog = .ok a) :
    ∃ t q, Done s prog t a ∧ Image n t q := by
  induction safe generalizing p with
  | ok => cases ok; exact ⟨_, _, .ok, image⟩
  | dead h =>
    have impossible : Never (run k (merge_sol m) p _ ) := h.lowered.executed
    rw [ok] at impossible
    exact False.elim impossible
  | stop | abort => contradiction
  | read hi path _ ih =>
    obtain ⟨_, _, h, mem⟩ := ih image (readStep image hi path ok)
    exact ⟨_, _, .read path h, mem⟩
  | set hi path _ _ ih =>
    obtain ⟨_, img, run⟩ := setStep image hi path ok
    obtain ⟨_, _, h, mem⟩ := ih img run
    exact ⟨_, _, .set path h, mem⟩
  | same hi hj px py _ ih =>
    have step := unionLoads image hi hj px py ok
    simp only [combine, BEq.rfl, ↓reduceIte, pureBind] at step
    obtain ⟨_, _, h, mem⟩ := ih image step
    exact ⟨_, _, .same px py h, mem⟩
  | union hi hj px py ne _ _ ih =>
    have step := unionLoads image hi hj px py ok
    obtain ⟨_, _, e, img, run⟩ := unionStep image (image.rootIn hi px) (image.rootIn hj py) ne step
    obtain ⟨_, _, h, mem⟩ := ih _ e img run
    exact ⟨_, _, .union px py ne e h, mem⟩

-- Allocate a consecutive prefix of unsolved ids, then run the client.
def allocate : Nat → Run α → Run α
  | 0, client => client
  | n+1, client => .op2 .TyUnsolved fun _ => allocate n client

theorem allocated (h : Image n blank p) (count : Nat) {client : Run α}
    (done : run k f p (allocate count client) = .ok a) :
    ∃ q, Image (n+count) blank q ∧ run k f q client = .ok a := by
  induction count generalizing n p with
  | zero => exact ⟨_, h, done⟩
  | succ count ih =>
    rw [allocate] at done
    obtain ⟨_, img, ok⟩ := freshStep h done
    have e : Forest.write blank n (.root .TyUnsolved) = blank := by
      funext i; simp [Forest.write, blank]
    rw [e] at img
    rw [show n + (count+1) = n+1+count by omega]
    exact ih img ok

theorem eval_refines (safe : Scoped n m blank client)
    (ok : eval_solve k (merge_sol m) (fun _ => allocate n client) = .ok a) :
    ∃ t, Done blank client t a := by
  match k with
  | 0 | 1 => contradiction
  | k+2 =>
    rw [entry] at ok
    have initial : Image 0 blank (.Page #[]) :=
      ⟨⟨.page, rfl, by intro i hi; omega⟩, by intros; omega⟩
    obtain ⟨_, img, done⟩ := allocated initial n ok
    rw [Nat.zero_add] at img
    obtain ⟨_, _, path, _⟩ := implements safe img done
    exact ⟨_, path⟩

end Handler
