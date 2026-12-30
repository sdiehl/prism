import Handlers

open PrismExtract

private def writeThenRead (n : Int) : StateM Int Int := do
  set n
  get

/-- A read after a write agrees with the standard state monad. -/
theorem write_read_law (s n : Int) : write_read s n = (writeThenRead n).run s := by rfl

/-- Exchange returns the old value and keeps the new one. -/
theorem exchange_law (s n : Int) : exchange s n = (s, n) := by rfl

/-- The modified write clause affects both the read and the final state. -/
theorem adjusted_law (s n : Int) : adjusted s n = (n + 1, n + 1) := by rfl

/-- The resumed computation observes its own update. -/
theorem update_law (s delta : Int) : update s delta = s + delta := by rfl

private def attempt (x : Int) : Except Unit Int := do
  let v ← if x < 0 then
    throw ()
  else
    pure x
  pure (v + 1)

private def finish (result : Except Unit Int) (fallback : Int) : Int :=
  match result with
    | .error _ => fallback
    | .ok v => v + 1

/-- The handler agrees with catching an exception after the computation. -/
theorem recover_law (x fallback : Int) : recover x fallback = finish (attempt x) fallback := by
  by_cases h : x < 0 <;> simp [recover, attempt, h, finish] <;> rfl

/-- Failure skips the rest of the computation and the return clause. -/
theorem fail_skips_return (x fallback : Int) (neg : x < 0) : recover x fallback = fallback := by
  simp [recover, neg]

#print axioms write_read_law
#print axioms recover_law
#print axioms fail_skips_return
