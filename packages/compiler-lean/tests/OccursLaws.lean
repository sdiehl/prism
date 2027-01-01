import Occurs

open PrismExtract PrismExtract.Solve

-- Collect type metavariables independently of the solver. A row tail
-- belongs to another namespace, but label arguments can contain types.
mutual
def metas : VTy → List Int
  | .VMeta i => [i]
  | .VApp f xs => metas f ++ manyMetas xs
  | .VCon _ xs | .VTuple xs | .VUnboxed _ xs => manyMetas xs
  | .VUsage t _ | .VForall _ t | .VRowForall _ t => metas t
  | .VRow (.Row ls _) => labelMetas ls
  | .VThunk c => compMetas c
  | _ => []

def manyMetas : List VTy → List Int
  | [] => []
  | x :: xs => metas x ++ manyMetas xs

def compMetas : CTy → List Int
  | .CRet t (.Row ls _) => metas t ++ labelMetas ls
  | .CFun xs c => manyMetas xs ++ compMetas c

def labelMetas : List Label → List Int
  | [] => []
  | .Label _ xs :: ls => manyMetas xs ++ labelMetas ls
end

private def Reports (i : Int) (xs : List Int) (r : Except ExtractionStop Bool) : Prop :=
  ∀ b, r = .ok b → (b = true ↔ i ∈ xs)

private theorem either {i xs ys a b} (ha : Reports i xs a) (hb : Reports i ys b) :
    Reports i (xs ++ ys) (a.bind fun found => if found then .ok true else b) := by
  cases a with
  | error => simp [Reports, Except.bind]
  | ok v =>
    have h := ha v rfl
    cases v <;> simp_all [Reports, Except.bind]

private theorem all_reports (i : Int) (n : Nat) :
    (∀ t, Reports i (metas t) (occurs_v n i t)) ∧
    (∀ ts, Reports i (manyMetas ts) (occurs_each n i ts)) ∧
    (∀ c, Reports i (compMetas c) (occurs_c n i c)) ∧
    (∀ ls, Reports i (labelMetas ls) (occurs_labels n i ls)) := by
  induction n with
  | zero => simp [Reports, occurs_v, occurs_each, occurs_c, occurs_labels]
  | succ n ih =>
    obtain ⟨ty, tys, comp, labels⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      cases t with
      | VApp f xs => exact either (ty f) (tys xs)
      | VRow r => cases r with | Row ls _ => exact labels ls
      | VThunk c => exact comp c
      | VTuple xs | VUnboxed _ xs | VCon _ xs => exact tys xs
      | VUsage x _ | VForall _ x | VRowForall _ x => exact ty x
      | _ => simp [Reports, occurs_v, metas]
    · intro ts
      cases ts with
      | nil => simp [Reports, occurs_each, manyMetas]
      | cons x xs => exact either (ty x) (tys xs)
    · intro c
      cases c with
      | CFun xs t => exact either (tys xs) (comp t)
      | CRet x r => cases r with | Row ls _ => exact either (ty x) (labels ls)
    · intro ls
      cases ls with
      | nil => simp [Reports, occurs_labels, labelMetas]
      | cons l rest => cases l with | Label _ xs => exact either (tys xs) (labels rest)

theorem occurs_exact (fuel : Nat) (i : Int) (t : VTy) (b : Bool)
    (h : occurs_v fuel i t = .ok b) : b = true ↔ i ∈ metas t :=
  (all_reports i fuel).1 t b h
