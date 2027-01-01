import Memos

open PrismExtract

-- Saving and restoring a computation preserves its entire request tree,
-- including failures, replies and nested suspended computations.
theorem force_delay (x : «#Run» Wire.Bytes) : «#force» («#delay» x) = x := by
  induction x <;> simp_all [«#force», «#delay»]

theorem delay_force (x : «#Delayed») : «#delay» («#force» x) = x := by
  induction x <;> simp_all [«#delay», «#force»]

def main : IO Unit := do
  match PrismExtract.observe 256 with
  | .ok (1, 3) => IO.println "(1, 3)"
  | _ => throw (IO.userError "unexpected demand or stale memo")
