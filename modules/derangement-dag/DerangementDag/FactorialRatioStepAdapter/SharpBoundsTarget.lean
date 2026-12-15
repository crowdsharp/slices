import DerangementDag.Specs
import Mathlib.Tactic.Ring
namespace DerangementDag.FactorialRatioStepAdapter
open DerangementDag.Specs
theorem factorial_ratio_step_ok : FactorialRatioStepAdapterSpec := by
  intro n S
  have h : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (n + 1))
  rw [mul_add, mul_div_cancel₀ _ h, Nat.factorial_succ, Nat.cast_mul]
  ring
#print axioms factorial_ratio_step_ok
end DerangementDag.FactorialRatioStepAdapter
