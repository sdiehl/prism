import AllSolver

open PrismExtract

-- Exercise the concrete union-find and abort handler, not the snapshot
-- assumption of ZonkLaws. Check the free-meta collector independently too.
def main : IO Unit := do
  let ty := Solve.VTy.VTuple [.VMeta 1, .VMeta 2, .VMeta 1]
  match @Solve.free_ty_metas_v Solve.Sol 256 ty with
  | .ok [1, 2] => pure ()
  | _ => throw (IO.userError "free metavariables lost order or multiplicity")
  match observe 4096 with
  | .ok (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1) => IO.println "(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1)"
  | .ok answer => throw (IO.userError s!"unexpected solver results {answer}")
  | _ => throw (IO.userError "unexpected stop or unhandled solver request")
