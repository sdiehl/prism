import Ranges
open PrismExtract

theorem signed_exact (n : Int) : Infer.IntegerRange.fits_signed n = true ↔ -(2^63) ≤ n ∧ n < 2^63 := by
  unfold Infer.IntegerRange.fits_signed
  split <;> simp_all <;> omega

theorem unsigned_exact (n : Int) : Infer.IntegerRange.fits_unsigned n = true ↔ 0 ≤ n ∧ n < 2^64 := by
  unfold Infer.IntegerRange.fits_unsigned
  split <;> simp_all <;> omega

theorem immediate_exact (n : Int) : Infer.IntegerRange.fits_immediate n = true ↔ -(2^62) ≤ n ∧ n < 2^62 := by
  unfold Infer.IntegerRange.fits_immediate Infer.IntegerRange.max_immediate
  split <;> simp_all <;> omega
