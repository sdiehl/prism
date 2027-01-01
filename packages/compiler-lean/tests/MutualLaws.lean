import Trees
import Measure

open PrismExtract

def sample : Tree Int := .Node 1 (.MoreTrees (.Node 0 .EmptyForest) .EmptyForest)

example : size 3 sample = .error .exhausted := rfl
example : size 4 sample = .ok 2 := rfl
example : measure [0, 1, 0] = 3 := rfl

def main : IO Unit := do
  match size 4 sample with
  | .ok n => IO.println n
  | .error _ => throw (IO.userError "tree walk stopped")
  IO.println (measure [0, 1, 0])
