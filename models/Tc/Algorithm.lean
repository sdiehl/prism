import Tc.Equality

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Prism

namespace Tc

/-- Failures of the executable checker, including unsupported fragments. -/
inductive TcError where
  | unknownVar : String → TcError
  | kindMismatch : Kind → Kind → TcError
  | typeMismatch : Ty → Ty → TcError
  | occursTy : Nat → Ty → TcError
  | occursRow : Nat → Row → TcError
  | rowMismatch : Row → Row → TcError
  | unsupported : String → TcError

/-- A failed check returns its first diagnostic. -/
abbrev TcM := Except TcError

mutual

/-- Infer a kind for the supported type syntax. -/
def inferKind (Γ : KindEnv) : Ty → TcM Kind
  | .unit | .int | .i64 | .u64 | .bool | .float | .char | .str => pure .type
  | .nat _ => pure .nat
  | .var x =>
    match lookup x Γ with
      | some k => pure k
      | none => throw (.unknownVar x)
  | .row r => checkRow Γ r *> pure .row
  | .fun ps eff ret =>
    do
      for p in ps do
        checkKind Γ p .type
      checkRow Γ eff
      checkKind Γ ret .type
      pure .type
  | .tuple fields =>
    do
      for field in fields do
        checkKind Γ field .type
      pure .type
  | .forallE x body =>
    do
      checkKind ((x, .type) :: Γ) body .type
      pure .type
  | .rowForall x body =>
    do
      checkKind ((x, .row) :: Γ) body .type
      pure .type
  | .app f x =>
    do
      let kf ← inferKind Γ f
      match kf with
        | .fun dom cod =>
          checkKind Γ x dom
          pure cod
        | other => throw (.kindMismatch (.fun .type .type) other)
  | .con _ _ => throw (.unsupported "constructor kind lookup")
  | .exist _ => throw (.unsupported "kinding unsolved type existential")

/-- Check a type against a known kind. -/
def checkKind (Γ : KindEnv) (t : Ty) (want : Kind) : TcM Unit := do
  let got ← inferKind Γ t
  if got = want then
    pure ()
  else
    throw (.kindMismatch want got)

/-- Check label arguments and any named tail in the kind environment. -/
def checkRow (Γ : KindEnv) : Row → TcM Unit
  | .empty => pure ()
  | .exist _ => pure ()
  | .var x =>
    match lookup x Γ with
      | some .row => pure ()
      | some k => throw (.kindMismatch .row k)
      | none => throw (.unknownVar x)
  | .extend _ args rest =>
    do
      for arg in args do
        checkKind Γ arg .type
      checkRow Γ rest

end

/-- Simultaneous substitutions for type and row existentials. -/
structure Subst where
  ty : Nat → Option Ty
  row : Nat → Option Row

mutual

/-- Apply a substitution once, including latent effects. -/
def applyTy (σ : Subst) : Ty → Ty
  | .fun ps eff ret => .fun (ps.map (applyTy σ)) (applyRow σ eff) (applyTy σ ret)
  | .con c args => .con c (args.map (applyTy σ))
  | .app f x => .app (applyTy σ f) (applyTy σ x)
  | .tuple fields => .tuple (fields.map (applyTy σ))
  | .row r => .row (applyRow σ r)
  | .forallE x body => .forallE x (applyTy σ body)
  | .rowForall x body => .rowForall x (applyTy σ body)
  | .exist n =>
    match σ.ty n with
      | some t => t
      | none => .exist n
  | other => other

/-- Substitute in every label argument and the terminal row. -/
def applyRow (σ : Subst) : Row → Row
  | .empty => .empty
  | .var x => .var x
  | .extend name args rest => .extend name (args.map (applyTy σ)) (applyRow σ rest)
  | .exist n =>
    match σ.row n with
      | some r => r
      | none => .exist n

end

/-! First-order unification. Search eliminates one existential at a time.
A separate comparison checks the answer against both original inputs. -/

private abbrev Binding := Nat × Ty

mutual

private def prepareTy : Ty → TcM (Ty × List Nat)
  | .exist n => pure (.exist n, [n])
  | .fun ps r t =>
    do
      let (qs, xs) ← prepareArgs ps
      let (s, ys) ← prepareRow r
      let (u, zs) ← prepareTy t
      pure (.fun qs (orderedRow s) u, xs ++ ys ++ zs)
  | .con c args =>
    do
      let (ts, xs) ← prepareArgs args
      pure (.con c ts, xs)
  | .tuple args =>
    do
      let (ts, xs) ← prepareArgs args
      pure (.tuple ts, xs)
  | .app f x =>
    do
      let (g, xs) ← prepareTy f
      let (y, ys) ← prepareTy x
      pure (.app g y, xs ++ ys)
  | .row r =>
    do
      let (s, xs) ← prepareRow r
      pure (.row (orderedRow s), xs)
  | .forallE .. | .rowForall .. => throw (.unsupported "quantified unification")
  | t => pure (t, [])

private def prepareArgs : List Ty → TcM (List Ty × List Nat)
  | [] => pure ([], [])
  | t :: ts =>
    do
      let (u, xs) ← prepareTy t
      let (us, ys) ← prepareArgs ts
      pure (u :: us, xs ++ ys)

private def prepareRow : Row → TcM (Row × List Nat)
  | .empty => pure (.empty, [])
  | .extend name args tail =>
    do
      let (ts, xs) ← prepareArgs args
      let (r, ys) ← prepareRow tail
      pure (.extend name ts r, xs ++ ys)
  | _ => throw (.unsupported "open row unification")

end

-- Only candidate bindings are needed here. Rigid clashes and unequal
-- arities cannot pass the independent check, even if search skips them.
mutual

private def nextTy : Ty → Ty → Option Binding
  | .exist n, .exist m => if n = m then none else some (n, .exist m)
  | .exist n, t | t, .exist n => some (n, t)
  | .fun ps r t, .fun qs s u => nextArgs ps qs <|> nextRow r s <|> nextTy t u
  | .app f x, .app g y => nextTy f g <|> nextTy x y
  | .tuple ts, .tuple us | .con _ ts, .con _ us => nextArgs ts us
  | .row r, .row s => nextRow r s
  | _, _ => none

private def nextArgs : List Ty → List Ty → Option Binding
  | t :: ts, u :: us => nextTy t u <|> nextArgs ts us
  | _, _ => none

private def nextRow : Row → Row → Option Binding
  | .extend _ ts r, .extend _ us s => nextArgs ts us <|> nextRow r s
  | _, _ => none

end

-- Substitution in this model is simultaneous. Push a new solution through
-- earlier images so a chain such as ?0 = ?1 = Int needs only one application.
private def extendSolution (σ : Subst) (n : Nat) (t : Ty) : Subst :=
  let one : Subst := ⟨fun m => if m = n then some t else none, fun _ => none⟩

  ⟨fun m => if m = n then some t else (σ.ty m).map (applyTy one), fun _ => none⟩

private def solve (t u : Ty) (σ : Subst) : Nat → TcM Subst
  | 0 => pure σ
  | fuel + 1 =>
    do
      let some (n, rhs) := nextTy (applyTy σ t) (applyTy σ u) | pure σ
      let (_, vars) ← prepareTy rhs
      if vars.contains n then
        throw (.occursTy n rhs)
      solve t u (extendSolution σ n rhs) fuel

private def candidate (t u : Ty) : TcM Subst := do
  let (a, xs) ← prepareTy t
  let (b, ys) ← prepareTy u
  solve a b ⟨fun _ => none, fun _ => none⟩ (xs.length + ys.length)

/-- Solve first-order equations with closed latent effects. Named variables
are rigid. Only type existentials may receive bindings. -/
def unify (t u : Ty) : TcM Subst := do
  let σ ← candidate t u
  match typeWitness (applyTy σ t) (applyTy σ u) with
    | some _ => pure σ
    | none => throw (.typeMismatch t u)

/-- Closed rows must agree in multiplicity and in every paired argument.
There is no tail variable to absorb an unmatched label. -/
def unifyRow (r s : Row) : TcM Subst := do
  let σ ← candidate (.row r) (.row s)
  match rowWitness (applyRow σ r) (applyRow σ s) with
    | some _ => pure σ
    | none => throw (.rowMismatch r s)

def inferExpr (_Γ : TermEnv) (_e : Expr) : TcM (Ty × Row) :=
  throw (.unsupported "expression inference")

/-- Abstract model of Rust `tc::check`. A real proof would replace this with an
extracted/verified model of `src/tc`, or avoid trusting it by checking emitted
certificates instead. -/
def rustTypecheck (_p : RustProgram) : TcM RustChecked :=
  throw (.unsupported "Rust typechecker model")

structure RustTcCert where
  scheme : String
  payload : String
  deriving Repr

inductive CheckedProgram where
  | checked : CheckedProgram

def checkRustTcCert (_cert : RustTcCert) : TcM CheckedProgram :=
  throw (.unsupported "Rust typechecker certificate validation")

end Tc

end Prism
