import Schedule

open PrismContracts
set_option autoImplicit false

private def slots := (List.range 11).map Int.ofNat

private theorem in_slots (x : Int) (h : 0 ≤ x ∧ x < 11) : x ∈ slots := by
  apply List.mem_map.mpr
  exact ⟨x.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩

private theorem complete
    (xs ys : List Int)
    (d : xs.Nodup)
    (incl : ∀ a ∈ xs, a ∈ ys)
    (n : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp d
      have hx := incl x (by simp)
      refine List.cons_perm_iff_perm_erase.mpr ⟨hx, ih _ tail ?_ ?_⟩
      · intro y hy
        have ne : y ≠ x := by
          rintro rfl
          contradiction
        exact (List.mem_erase_of_ne ne).mpr (incl y (by simp [hy]))
      · rw [List.length_erase_of_mem hx, ← n]
        simp

private theorem perm_fold
    (f : Int → Int → Int)
    (swap : ∀ x y z, f x (f y z) = f y (f x z))
    {xs ys : List Int}
    (p : xs.Perm ys) : xs.foldr f 0 = ys.foldr f 0 := by
  induction p with
    | nil => rfl
    | cons x _ ih => exact congrArg (f x) ih
    | swap x y _ => exact swap y x _
    | trans _ _ ih jh => exact ih.trans jh

private theorem schedule
    (a b c d e f g h i j k : Int)
    (bounds : ∀ x ∈ [a, b, c, d, e, f, g, h, i, j, k], 0 ≤ x ∧ x < 11)
    (unique : [a, b, c, d, e, f, g, h, i, j, k].Nodup) :
    [a, b, c, d, e, f, g, h, i, j, k].Perm slots :=
  complete _ _ unique (fun x hx => in_slots x (bounds x hx)) rfl

set_option maxHeartbeats 4000000

/-- A complete schedule sums to 0 + … + 10. -/
theorem checksum_correct : checksum.ensures1 := by
  intro a b c d e f g h i j k valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at valid
  have p := schedule a b c d e f g h i j k (by simp; grind) (by simp [List.nodup_cons]; grind)
  have total := perm_fold (· + ·) Int.add_left_comm p
  simp only [List.foldr_cons, List.foldr_nil, Int.add_zero] at total
  simp only [PrismExtract.checksum, decide_eq_true_eq]
  exact total

/-- The maximum assigned slot is the last available slot. -/
theorem latest_correct : latest.ensures1 := by
  intro a b c d e f g h i j k valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at valid
  have p := schedule a b c d e f g h i j k (by simp; grind) (by simp [List.nodup_cons]; grind)
  have swap (x y z : Int) : max x (max y z) = max y (max x z) := by
    rw [← Int.max_assoc, Int.max_comm x y, Int.max_assoc]
  have peak := perm_fold max swap p
  simp only [List.foldr_cons, List.foldr_nil] at peak
  simp only [PrismExtract.latest, decide_eq_true_eq, ← Int.max_def]
  exact peak

private theorem found
    (p : Prop)
    [Decidable p]
    (b : Bool) : (if p then true else b) = true ↔ p ∨ b = true := by by_cases h : p <;> simp [h]

/-- Every slot in range has an assignment. -/
theorem occupied_correct : occupied.ensures1 := by
  intro q a b c d e f g h i j k valid bound
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at valid bound
  have p := schedule a b c d e f g h i j k (by simp; grind) (by simp [List.nodup_cons]; grind)
  have member := p.mem_iff.mpr (in_slots q bound)
  simp only [PrismExtract.occupied, decide_eq_true_eq, found, beq_iff_eq]
  simpa using member

#print axioms checksum_correct
#print axioms latest_correct
#print axioms occupied_correct
