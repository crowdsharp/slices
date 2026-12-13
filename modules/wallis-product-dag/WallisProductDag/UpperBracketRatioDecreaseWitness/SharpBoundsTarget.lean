import WallisProductDag.Specs
import Mathlib.Tactic.Linarith
namespace WallisProductDag.UpperBracketRatioDecreaseWitness
open WallisProductDag.Specs
theorem upper_bracket_ratio_ok : UpperBracketRatioDecreaseWitnessSpec := by
  intro n hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  have hnPos : 0 < 2 * (n : ℝ) := by linarith
  have hNext : 0 < 2 * ((n : ℝ) + 1) := by linarith
  have hSquare : 0 < 4 * ((n : ℝ) + 1) ^ 2 - 1 := by nlinarith
  rw [div_mul_div_comm]
  apply (div_lt_div_iff₀ (mul_pos hNext hSquare) hnPos).2
  nlinarith only [mul_pos hNext (show 0 < 2 * ((n : ℝ) + 1) + 1 by linarith)]
#print axioms upper_bracket_ratio_ok
end WallisProductDag.UpperBracketRatioDecreaseWitness
