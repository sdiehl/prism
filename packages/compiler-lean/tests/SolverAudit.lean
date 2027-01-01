import Lean
import OpenProduction

-- Check transitive dependencies, including generated and imported definitions.
-- A placeholder or a new axiom anywhere in a proof must fail the solver gate.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [``Handler.production_unify, ``ClosedRows.production_rows,
               ``MixedStorage.production, ``MixedStorage.disjoint,
               ``OpenRows.openSound, ``OpenRows.production_open, ``OpenRows.separate] do
    for ax in ← Lean.collectAxioms root do
      unless allowed.contains ax do
        throwError "{root} depends on unexpected axiom {ax}"
