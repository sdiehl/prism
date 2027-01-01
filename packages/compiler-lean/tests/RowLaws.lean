import Rows

def main : IO Unit := do
  match PrismExtract.observe 256 with
  | .ok (4, 1) => IO.println "(4, 1)"
  | _ => throw (IO.userError "wrong mutation witness or reduced cost")
