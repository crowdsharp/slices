import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-trig-cosine-minimax-a25-b7-k1` — Harmonic Analysis · Trigonometric Polynomial Extremals):
    Two-Harmonic Trigonometric Cosine Minimax Floor Constant for 25 cos(1θ) + 7 cos(2θ).
    Exact uniform negative-lobe bound for 25 cos(1θ) + 7 cos(2θ): completing the Chebyshev square cos(2x) = 2cos²(x) − 1 yields sharp constant b + a²/(8b) = 1017/56 < triangle bound a + b = 32. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ θ : ℝ,
    -((25 : ℝ) * Real.cos ((1 : ℝ) * θ) + (7 : ℝ) * Real.cos ((2 : ℝ) * θ)) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1017/56 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro θ
  rw [one_mul, Real.cos_two_mul]
  nlinarith only [sq_nonneg (Real.cos θ + (25/28 : ℝ))]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (1017/56 : ℝ) ≤ C := by
  have hx := h.2 (Real.arccos (-(25/28 : ℝ)))
  have hc : Real.cos (Real.arccos (-(25/28 : ℝ))) = -(25/28 : ℝ) :=
    Real.cos_arccos (by norm_num) (by norm_num)
  rw [one_mul, Real.cos_two_mul, hc] at hx
  norm_num at hx
  exact hx

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
