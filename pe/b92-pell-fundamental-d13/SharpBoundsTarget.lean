import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fundamental Pell Solution x² - 13y² = 1: x₁ ≤ C (Exact 649) (Minimal positive Pell solution (x₁, y₁) = (649, 180) for D = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - 13 * (y : ℤ) ^ 2 = 1 ∧ (x : ℝ) ≤ C

theorem target_bound : target_pred (649) := by
  refine ⟨649, 180, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
