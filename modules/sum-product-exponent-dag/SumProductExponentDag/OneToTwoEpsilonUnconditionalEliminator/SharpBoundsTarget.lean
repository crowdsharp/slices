import SumProductExponentDag.Specs
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace SumProductExponentDag.OneToTwoEpsilonUnconditionalEliminator


theorem one_to_two_eps_sum_prod_ok : SumProductExponentDag.Specs.OneToTwoEpsilonUnconditionalEliminatorSpec := by

  intro floor ε hlo hhi A
  rw [one_mul]
  by_cases he : A.card=0
  · rw [he,Nat.cast_zero,Real.zero_rpow (by linarith)]
    positivity
  have hA : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1≤A.card)
  calc
    _ ≤ (A.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by linarith)
    _ = (A.card : ℝ) := Real.rpow_one _
    _ ≤ _ := by exact_mod_cast (floor A).1


end SumProductExponentDag.OneToTwoEpsilonUnconditionalEliminator
