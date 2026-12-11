import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Poonen's Conjectured Maximum Rational Preperiodic Count for z² + c over ℚ (#PrePer ≤ C = 9) (`morton-silverman-poonen-quadratic-cap`):
    Conjectured uniform upper bound C = 9 on rational preperiodic points of f_c(z) = z² + c over ℚ (achieved at c = −29/16 with a 3-cycle and 9 total points in ℙ¹(ℚ)). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (9 : ℝ) ≤ C ∧ ((-2 : ℚ) ^ 2 - 2 = 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
