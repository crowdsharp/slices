import PlunneckeRuzsaDag.Specs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Pointwise

namespace PlunneckeRuzsaDag.RuzsaDirectSelfDifferenceBoundWitness

theorem ruzsa_self_diff_k2_ok : Specs.RuzsaDirectSelfDifferenceBoundWitnessSpec := by
  intro A B K hA _ hsum
  change ((A + B).card : ℝ) ≤ K * (A.card : ℝ) at hsum
  change ((B - B).card : ℝ) ≤ K ^ 2 * (A.card : ℝ)
  have htri : ((B - B).card : ℝ) * (A.card : ℝ) ≤
      ((A + B).card : ℝ) ^ 2 := by
    norm_cast
    simpa [add_comm B A, pow_two] using Finset.ruzsa_triangle_inequality_sub_add_add B A B
  have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ (A + B).card by positivity) hsum 2
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine le_of_mul_le_mul_right ?_ hApos
  calc
    ((B - B).card : ℝ) * (A.card : ℝ) ≤ ((A + B).card : ℝ) ^ 2 := htri
    _ ≤ (K * (A.card : ℝ)) ^ 2 := hsq
    _ = K ^ 2 * (A.card : ℝ) * (A.card : ℝ) := by ring

#print axioms ruzsa_self_diff_k2_ok
end PlunneckeRuzsaDag.RuzsaDirectSelfDifferenceBoundWitness
