import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Large Sieve base-case inequality (`N = 1`, `R ≤ ⌊1/δ⌋` well-spaced points): `R * |a|^2 ≤ C * (1 / δ) * |a|^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (R : ℕ) (δ a : ℝ), 0 < δ → (R : ℝ) * δ ≤ 1 →
    (R : ℝ) * a ^ 2 ≤ C * (1 / δ) * a ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro R δ a hδ h
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hδ).mpr h) (sq_nonneg _)
end SharpBounds

#print axioms SharpBounds.target_bound
