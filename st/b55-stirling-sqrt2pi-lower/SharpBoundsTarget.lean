import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Universal Stirling Lower Constant:
    for all `n ≥ 1`, `C · √n · (n / e)^n ≤ n!` (exact `C = √(2 π)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → C * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2506628274631/1000000000000) := by
  intro n hn
  have hc : (2506628274631/1000000000000:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    calc
      _ ≤ 2*(3.14159265358979323846:ℝ) := by norm_num
      _ ≤ _ := by linarith only [Real.pi_gt_d20]
  calc
    _ ≤ Real.sqrt (2*Real.pi) * Real.sqrt (n:ℝ) *
        ((n:ℝ)/Real.exp 1)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
        (by positivity)
    _ = Real.sqrt (2*Real.pi*(n:ℝ)) * ((n:ℝ)/Real.exp 1)^n := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
    _ ≤ _ := Stirling.le_factorial_stirling n

end SharpBounds

#print axioms SharpBounds.target_bound
