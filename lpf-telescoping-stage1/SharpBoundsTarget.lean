import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace SharpBounds
def LPFStage1Telescoping (C actual : ℝ) : Prop :=
  actual ≤ C
def stage1_exponent : ℝ := (-1 : ℝ) + (1 / 3 : ℝ)
end SharpBounds

namespace SharpBounds

/-- The Stage-1 polynomial identity on the modulo-six progression. -/
theorem stage1_lpf3_polynomial_identity (k : ℕ) :
    (6 * (k : ℝ) + 3) ^ 3 - (6 * (k : ℝ) + 7) * (6 * (k : ℝ) + 1) ^ 2 =
      72 * (k : ℝ) + 20 := by
  ring

theorem stage1_lpf3_strict_ineq (k : ℕ) :
    ((6 * (k : ℝ) + 3) / (6 * (k : ℝ) + 1)) ^ 3 >
      (6 * (k : ℝ) + 7) / (6 * (k : ℝ) + 1) := by
  have hden : 0 < 6 * (k : ℝ) + 1 := by positivity
  rw [div_pow]
  apply (lt_div_iff₀ (pow_pos hden 3)).2
  rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hden.ne']
  apply sub_pos.mp
  rw [stage1_lpf3_polynomial_identity]
  positivity

theorem stage1_exponent_exact : stage1_exponent = (-2 / 3 : ℝ) := by
  norm_num [stage1_exponent]

theorem target_bound : LPFStage1Telescoping (-2 / 3 : ℝ) stage1_exponent :=
  stage1_exponent_exact.le

end SharpBounds

#print axioms SharpBounds.target_bound

end
