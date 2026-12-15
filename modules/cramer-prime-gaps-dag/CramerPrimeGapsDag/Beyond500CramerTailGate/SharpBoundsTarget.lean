import CramerPrimeGapsDag.Specs

namespace CramerPrimeGapsDag.Beyond500CramerTailGate

open Specs

theorem beyond_500_cramer_gate_ok : Beyond500CramerTailGateSpec := by
  rintro hsmall _ _ ⟨C, hC, htail⟩
  refine ⟨max 2 C, hC.trans_le (le_max_right _ _), ?_⟩
  intro p q h3 hpq hp hq hgap
  by_cases h500 : p ≤ 500
  · exact (hsmall p q h3 h500 hpq hp hq hgap).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (htail p q (lt_of_not_ge h500) hpq hp hq hgap).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms beyond_500_cramer_gate_ok

end CramerPrimeGapsDag.Beyond500CramerTailGate
