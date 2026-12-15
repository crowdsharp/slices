import CohenLenstraClassDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CohenLenstraClassDag.GaussReducedThreeASquaredBoundWitness


theorem gauss_3a2_le_d_ok : CohenLenstraClassDag.Specs.GaussReducedThreeASquaredBoundWitnessSpec := by
  intro d a c b hd hab hac
  have ha : (0 : ℤ) ≤ a := by positivity
  have hc : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hb : b^2 ≤ (a : ℤ)^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hab _
  have hmul := mul_le_mul_of_nonneg_left hc ha
  have h : 3 * (a : ℤ)^2 ≤ (d : ℤ) := by nlinarith
  exact_mod_cast h

end CohenLenstraClassDag.GaussReducedThreeASquaredBoundWitness
