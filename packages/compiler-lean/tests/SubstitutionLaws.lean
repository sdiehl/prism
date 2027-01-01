import Substitution

open PrismExtract PrismExtract.Solve

abbrev Names := Data.Name.Name TyVarSpace
abbrev Bindings := PrismExtract.Map Names VTy Canonical

-- Interpret the search tree by integer identity, independently of the
-- extracted Ord dictionary, cached heights and executable map lookup.
def lookup (i : Int) : Bindings → Option VTy
  | .Tip => none
  | .Bin _ (.Name j) value left right =>
    if i < j then lookup i left else if j < i then lookup i right else some value

-- Fuel exhaustion is not a successful substitution. No other stop is legal.
inductive Gives (expected : α) : Except ExtractionStop α → Prop where
  | ok : Gives expected (.ok expected)
  | exhausted : Gives expected (.error .exhausted)

theorem Gives.bind {x : α} {y : β} {r : Except ExtractionStop α} {f : α → Except ExtractionStop β}
    (h : Gives x r) (k : Gives y (f x)) : Gives y (r.bind f) := by
  cases h with
  | ok => exact k
  | exhausted => exact .exhausted

private theorem lookup_sound (i : Int) (m : Bindings) (n d : Nat) :
    Gives (lookup i m) (Data.Map.map_lookup n
      (Data.Name.«$instance».ordName.cmp d) (Data.Name.«$instance».eqName.eq d) (.Name i) m) := by
  induction n generalizing m with
  | zero => exact .exhausted
  | succ n ih =>
    cases m with
    | Tip => exact .ok
    | Bin _ name v l r =>
      cases name with
      | Name j =>
        cases d with
        | zero => exact .exhausted
        | succ d =>
          simp only [Data.Map.map_lookup, Data.Name.«$instance».ordName.cmp, Except.bind, lookup]
          by_cases lt : i < j
          · simpa [lt] using ih l
          by_cases gt : j < i
          · simpa [lt, gt, gt_iff_lt] using ih r
          simp [lt, gt, gt_iff_lt]
          exact .ok

-- Simultaneous substitution: never substitute again inside a replacement.
-- The relation permits arbitrary replacements, including open types.
mutual
inductive Replaces (σ : Int → Option VTy) : VTy → VTy → Prop where
  | int : Replaces σ .VInt .VInt
  | bool : Replaces σ .VBool .VBool
  | unit : Replaces σ .VUnit .VUnit
  | str : Replaces σ .VString .VString
  | float : Replaces σ .VFloat .VFloat
  | nat : Replaces σ (.VNat n) (.VNat n)
  | hole : Replaces σ (.VMeta i) (.VMeta i)
  | rigid (i : Int) : Replaces σ (.VVar (.Name i)) ((σ i).getD (.VVar (.Name i)))
  | usage : Replaces σ x y → Replaces σ (.VUsage x ns) (.VUsage y ns)
  | tuple : ReplacesEach σ xs ys → Replaces σ (.VTuple xs) (.VTuple ys)
  | con : ReplacesEach σ xs ys → Replaces σ (.VCon c xs) (.VCon c ys)

inductive ReplacesEach (σ : Int → Option VTy) : List VTy → List VTy → Prop where
  | nil : ReplacesEach σ [] []
  | cons : Replaces σ x y → ReplacesEach σ xs ys → ReplacesEach σ (x :: xs) (y :: ys)
end

private theorem traverse_sound {σ : Int → Option VTy}
    (f : VTy → Except ExtractionStop VTy)
    (step : ∀ {x y}, Replaces σ x y → Gives y (f x))
    (n : Nat) {xs ys} (h : ReplacesEach σ xs ys) :
    Gives ys («$derive».Traverse.Solve.VTy.«0» n xs f) := by
  induction n generalizing xs ys with
  | zero => exact .exhausted
  | succ n ih =>
    cases h with
    | nil => exact .ok
    | cons a b => exact (step a).bind ((ih b).bind .ok)

theorem substitution_sound {σ : Int → Option VTy} (m : Bindings)
    (rep : ∀ i, lookup i m = σ i) (rows) (fuel : Nat) {x y} (h : Replaces σ x y) :
    Gives y (apply_v fuel (.Subst m rows) x) := by
  induction fuel generalizing x y with
  | zero => exact .exhausted
  | succ n ih =>
    cases h with
    | rigid i =>
      rw [← rep i]
      exact (lookup_sound i m n n).bind (by cases lookup i m <;> exact .ok)
    | usage a =>
      cases n with
      | zero => exact .exhausted
      | succ => exact (ih a).bind .ok
    | con hs =>
      cases hs with
      | nil => exact .ok
      | cons a b =>
        cases n with
        | zero => exact .exhausted
        | succ d => exact (traverse_sound _ ih d (.cons a b)).bind .ok
    | tuple hs =>
      cases n with
      | zero => exact .exhausted
      | succ d => exact (traverse_sound _ ih d hs).bind .ok
    | _ => exact .ok

-- Quantification removes the bound identity from the substitution. The
-- replacement and binder spelling are arbitrary in this singleton test.
theorem shadowed (i : Int) (name : String) (replacement : VTy) :
    let body := VTy.VForall (.Binder (.Name i) name) (.VVar (.Name i))
    let s := Subst.Subst (.Bin 1 (.Name i) replacement .Tip .Tip) .Tip
    apply_v 16 s body = .ok body := by
  simp [apply_v, Data.Map.map_delete, Data.Name.bound_name, Except.bind,
    Data.Name.«$instance».ordName.cmp, Data.Map.map_lookup]
