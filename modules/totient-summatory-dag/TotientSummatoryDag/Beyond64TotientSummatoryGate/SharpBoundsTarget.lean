import TotientSummatoryDag.Specs

open scoped Classical

namespace TotientSummatoryDag.Beyond64TotientSummatoryGate


theorem beyond_64_totient_gate_ok : TotientSummatoryDag.Specs.Beyond64TotientSummatoryGateSpec := by
  intro _ _ hsmall hlarge
  obtain ⟨C, hC, htail⟩ := hlarge
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N hN
  let W := (N : ℝ) * Real.log (Real.log (N : ℝ))
  let E := |(((Finset.Icc 1 N).sum Nat.totient : ℕ) : ℝ) -
    (3 / Real.pi ^ 2) * (N : ℝ)^2|
  have he : 0 ≤ E := abs_nonneg _
  change E ≤ max 1 C * (N : ℝ) * Real.log (Real.log (N : ℝ))
  rw [mul_assoc]
  change E ≤ max 1 C * W
  by_cases h64 : N ≤ 64
  · have hb : E ≤ W := by simpa only [one_mul] using hsmall N hN h64
    exact hb.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) (he.trans hb))
  · have hb := htail N (by omega)
    rw [mul_assoc] at hb
    change E ≤ C * W at hb
    have hw := nonneg_of_mul_nonneg_right (he.trans hb) hC
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

end TotientSummatoryDag.Beyond64TotientSummatoryGate
