import Clauses

open PrismContracts

example : increase.ensures1 := by
  intro x _
  apply decide_eq_true
  change (x + 1 + 1) - x = 2
  omega

example : increase.ensures2 := by
  intro x hx
  simp [PrismExtract.increase] at *
  omega

example : negate_if.ensures1 := by
  intro b x _
  cases b <;> simp [PrismExtract.negate_if]

example : zero.ensures1 := by unfold zero.ensures1; decide +kernel

-- Refuting an open proposition must remain possible after extraction.
example : ¬wrong.ensures1 := by
  intro claim
  have h := claim 0
  simp [PrismExtract.wrong] at h
