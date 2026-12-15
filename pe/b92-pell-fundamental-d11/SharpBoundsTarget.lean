import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fundamental Pell Solution x² - 11y² = 1: x₁ ≤ C (Exact 10) (Minimal positive Pell solution (x₁, y₁) = (10, 3) for D = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - 11 * (y : ℤ) ^ 2 = 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (10) := by
  refine ⟨10, 3, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
