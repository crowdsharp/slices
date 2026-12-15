import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fundamental Pell Solution x² - 8y² = 1: x₁ ≤ C (Exact 3) (Minimal positive Pell solution (x₁, y₁) = (3, 1) for D = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - 8 * (y : ℤ) ^ 2 = 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (3) := by
  refine ⟨3, 1, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
