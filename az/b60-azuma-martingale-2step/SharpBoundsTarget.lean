import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Two-step Azuma–Hoeffding MGF bound: `cosh(t*c1) * cosh(t*c2) ≤ exp(C * t^2 * (c1^2 + c2^2))` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t c1 c2 : ℝ,
    Real.cosh (t * c1) * Real.cosh (t * c2) ≤ Real.exp (C * t ^ 2 * (c1 ^ 2 + c2 ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro t a b
  calc
    _ ≤ Real.exp ((t*a)^2/2) * Real.exp ((t*b)^2/2) :=
      mul_le_mul (Real.cosh_le_exp_half_sq _) (Real.cosh_le_exp_half_sq _)
        (Real.cosh_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SharpBounds

#print axioms SharpBounds.target_bound
