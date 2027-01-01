import RowCollector
import MixedStorage

open PrismExtract Prism.Tc Forest Unification Handler ClosedRows
open PrismExtract.Solve hiding Subst Row

namespace OpenRows

variable {s t : Heap} {n m k : Nat} {σ : Subst}

theorem widen (h : Scoped n m s p) : Scoped (n+1) m s p := by
  induction h with
  | ok => exact .ok
  | stop => exact .stop
  | abort => exact .abort
  | dead h => exact .dead h
  | read hi path _ ih => exact .read (Nat.lt_succ_of_lt hi) path ih
  | set hi path sort _ ih => exact .set (Nat.lt_succ_of_lt hi) path sort ih
  | same hi hj a b _ ih => exact .same (by omega) (by omega) a b ih
  | union hi hj a b ne sort _ ih => exact .union (by omega) (by omega) a b ne sort ih

theorem noValue {p : Run α} (h : Done s p t a) (dead : Never p) : False := by
  induction h with
  | ok => exact dead
  | _ => rename_i ih; exact ih (dead _)

-- A payload run cannot change the separately allocated tail. A bound
-- on links suffices here, even for transient intermediate forests.
def Bounded (n : Nat) (s : Heap) :=
  ∀ i j, i < n → s i = .parent j → j < n

theorem Bounded.root (h : Bounded n s) (hi : i < n) (path : Find s i r d) : r < n := by
  induction path with
  | here => exact hi
  | next edge _ ih => exact ih (h _ _ hi edge)

theorem Bounded.edit (h : Bounded n s) (v : Slot) (safe : ∀ j, v = .parent j → j < n) :
    Bounded n (write s i v) := by
  intro x j hx e
  unfold write at e
  split at e
  · exact safe j e
  · exact h _ _ hx e

theorem frame {p : Run α} (safe : Scoped n 1 s p) (bound : Bounded n s)
    (done : Done s p t a) : t n = s n := by
  induction safe with
  | ok => cases done; rfl
  | abort | stop => cases done
  | dead h => exact False.elim (noValue done h)
  | read hi path _ ih =>
    cases done with
    | read q rest =>
      obtain ⟨rfl,rfl⟩ := path.unique q
      exact ih bound rest
  | set hi path _ _ ih =>
    cases done with
    | set q rest =>
      obtain ⟨rfl,rfl⟩ := path.unique q
      have lt := bound.root hi path
      rw [ih (bound.edit _ (by intros; contradiction)) rest]
      simp [write,Ne.symm (Nat.ne_of_lt lt)]
  | same hi hj px py _ ih =>
    cases done with
    | same _ _ rest => exact ih bound rest
    | union p q ne =>
      exact False.elim (ne ((p.unique px).1.trans (py.unique q).1))
  | @union i j state r d u e _ _ hi hj px py ne _ _ ih =>
    cases done with
    | same p q => exact False.elim (ne ((px.unique p).1.trans (q.unique py).1))
    | @union _ _ _ _ _ _ _ fuel v _ _ _ p q _ merge rest =>
      obtain ⟨rfl,rfl⟩ := px.unique p
      obtain ⟨rfl,rfl⟩ := py.unique q
      have hr := bound.root hi px
      have hu := bound.root hj py
      have one : (if r < u then @merge_sol Sol 1 d e else @merge_sol Sol 1 e d) = .ok v := by
        cases fuel with
        | zero => split at merge <;> contradiction
        | succ => exact merge
      have links : Bounded n (join state r u v) := by
        unfold join
        apply Bounded.edit
        · exact bound.edit _ (by intros; contradiction)
        · intro j edge; cases edge; omega
      rw [ih _ one links rest]
      simp only [join,write]
      split <;> try omega
      split <;> first | omega | rfl

-- Partial correctness and safety on returning paths compose together.
structure Rule (n : Nat) (s : Heap) (p : Run α) (post : Heap → α → Prop) : Prop where
  safe : ∀ m, Scoped n m s p
  result : ∀ t a, Done s p t a → post t a

theorem Rule.bind {p : Run α} {f : α → Run β} {P : Heap → α → Prop} {Q : Heap → β → Prop}
    (h : Rule n s p P) (next : ∀ u a, P u a → Rule n u (f a) Q) : Rule n s (p.bind f) Q := by
  constructor
  · intro m
    exact (h.safe m).bind fun u a run => (next u a (h.result u a run)).safe m
  · intro t b run
    obtain ⟨u,a,one,rest⟩ := splitRun run
    exact (next u a (h.result u a one)).result _ _ rest

theorem Rule.ret (h : P s a) : Rule n s (.ok a) P :=
  ⟨fun _ => .ok, by intro _ _ h'; cases h'; exact h⟩

theorem Rule.stop : Rule n s (.error e) P := ⟨fun _ => .stop, by intro _ _ h; cases h⟩

theorem Rule.dead (h : Never p) : Rule n s p P :=
  ⟨fun _ => .dead h, fun _ _ run => False.elim (noValue run h)⟩

theorem Rule.quiet (h : RowCollector.Quiet p) : Rule n s p (fun t _ => t = s) := by
  rcases h with rfl | ⟨_,rfl,_⟩
  · exact .stop
  · exact .ret rfl

end OpenRows
