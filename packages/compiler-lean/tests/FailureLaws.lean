import Failures

open PrismExtract

example : again 2 (-1) = .error .failed := rfl
example : recursive 3 (-1) = .ok 0 := rfl
example : recursive 3 1 = .error .exhausted := rfl
example : unsafe_ratio 1 0 = .error .divisionByZero := rfl
example : protect 1 (fun _ => .error .bounds) 0 = .error .bounds := rfl
example : try_callback 2 (-1) = .ok 42 := rfl
example : try_callback 2 2 = .ok 3 := rfl

def main : IO Unit := do
  for result in [try_callback 2 (-1), try_callback 2 2, recursive 3 (-1), unsafe_ratio 1 (-1)] do
    match result with
    | .ok x => IO.println x
    | .error _ => throw (IO.userError "unexpected extraction stop")
