import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Orthogonal Von Neumann Trace Inequality:
    for `a1 ≥ a2 ≥ 0`, `b1 ≥ b2 ≥ 0`, and orthogonal `U` (`U^T U = I`),
    `|tr(diag(a) U diag(b) U^T)| ≤ C · (a1 b1 + a2 b2)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a1 a2 b1 b2 θ : ℝ),
    0 ≤ a2 → a2 ≤ a1 → 0 ≤ b2 → b2 ≤ b1 →
    |a1 * b1 * (Real.cos θ) ^ 2 + a1 * b2 * (Real.sin θ) ^ 2 +
     a2 * b1 * (Real.sin θ) ^ 2 + a2 * b2 * (Real.cos θ) ^ 2| ≤ C * (a1 * b1 + a2 * b2)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro a₁ a₂ b₁ b₂ θ ha₂ ha hb₂ hb
  have ha₁ := ha₂.trans ha
  have hb₁ := hb₂.trans hb
  have hpos : 0 ≤ a₁*b₁*Real.cos θ^2 + a₁*b₂*Real.sin θ^2 +
      a₂*b₁*Real.sin θ^2 + a₂*b₂*Real.cos θ^2 := by positivity
  rw [abs_of_nonneg hpos,one_mul]
  have h := congrArg (fun t : ℝ => (a₁*b₁+a₂*b₂)*t) (Real.sin_sq_add_cos_sq θ)
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sq_nonneg (Real.sin θ))
  nlinarith only [h,hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
