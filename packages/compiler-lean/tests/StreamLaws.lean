import Streams

open PrismExtract

example : squares 2 1 = .error .exhausted := rfl
example : squares 4 2 = .ok 1 := rfl
example : cells 1 (-1) = .error .bounds := rfl
example : cells 1 0 = .error .bounds := rfl

private def result {α : Type} (v : «#Run» α) : IO α :=
  match v with
  | .ok x => pure x
  | .error _ => throw (IO.userError "unexpected stop")
  | _ => throw (IO.userError "unhandled request")

def main (args : List String) : IO Unit := do
  for seed in ([0, 1, 42, 18446744073709551615] : List (BitVec 64)) do
    IO.println s!"{← result (sample 64 seed)} {← result (pair_sum 64 seed)} {← result (draws 64 seed)}"
  for n in [1, 2, 7, 32] do
    IO.println s!"{← result (squares 64 n)} {← result (cells 64 n)}"
  for s in args do
    IO.println s!"{← result (text_digest 64 s)} {← result (raw_digest 64 s)}"
