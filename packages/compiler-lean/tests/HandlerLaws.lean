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

/-- The read sees the temporary write. The return clause runs before the
write clause regains control, at which point it restores the old state. -/
theorem resume_before_restore (s n : Int) (h : s < n) :
    scoped_write s n = (n, s) ∧ resume_trace s n = (12, 1234) := by
  simp [scoped_write, resume_trace, h]

/-- Without a write, only the read and return clause run. -/
theorem read_without_write (s n : Int) (h : ¬ s < n) :
    scoped_write s n = (s, s) ∧ resume_trace s n = (2, 23) := by
  simp [scoped_write, resume_trace, h]

/-- The returned value differs from the final cell exactly on the longer trace. -/
theorem trace_detects_temporary_write (s n : Int) :
    (scoped_write s n).1 ≠ (scoped_write s n).2 ↔ (resume_trace s n).2 = 1234 := by
  by_cases h : s < n
  · obtain ⟨state, events⟩ := resume_before_restore s n h
    simp [state, events, (Int.ne_of_lt h).symm]
  · obtain ⟨state, events⟩ := read_without_write s n h
    simp [state, events]

#print axioms resume_before_restore
#print axioms read_without_write
#print axioms trace_detects_temporary_write
#print axioms write_read_law
#print axioms recover_law
#print axioms fail_skips_return

theorem match_resumes_once (x y : Int) : matched x y = if x < y then y else x := by
  by_cases h : x < y <;> simp [matched, h]

theorem forwarded_returns (x : Int) :
    forwarded x = if x < 0 then 3 else x + 1 + 2 + 3 := by
  by_cases h : x < 0 <;> simp [forwarded, h]

#print axioms match_resumes_once
#print axioms forwarded_returns
