import Runners

-- Pin the observations independently of both generated backends.
def main : IO Unit := do
  match PrismExtract.observe 256 with
  | .ok ((a, b), some s, [x, y], text, [n]) =>
    unless (a, b, s, x, y, text, n) == (10, 11, "xb", 3, 7, "okecho", 6) do
      throw (IO.userError "handler order or value changed")
    IO.println s!"(({a}, {b}), Some(\"{s}\"), [{x}, {y}], \"{text}\", [{n}])"
  | _ => throw (IO.userError "unexpected handler result")
