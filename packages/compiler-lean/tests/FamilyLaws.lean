import Families

open PrismExtract

-- The environment is restored, the updated state persists, and messages
-- arrive in source order across the inner delimiter.
theorem state_survives_local (env initial : Int) :
    let updated := initial + (env + 1)
    observe 16 env initial = .ok (((env, updated), updated), ["before", "inside"]) := rfl

example : observe 1 2 5 = .error .exhausted := rfl

def main : IO Unit := do
  for (env, initial) in [(2, 5), (-4, 0)] do
    match observe 16 env initial with
    | .ok (((x, y), z), [a, b]) => IO.println s!"((({x}, {y}), {z}), [\"{a}\", \"{b}\"])"
    | _ => throw (IO.userError "unhandled request or unexpected writer output")
