import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Aczél Hyperbolic Cauchy–Schwarz Sharp Constant (C = 1) (`w6-aczel-lorentz-ratio-one`):
    Exact sharp constant 1 in Aczél's Lorentz-signature inequality (equality when a₀ B = b₀ A). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a0 b0 A B : ℝ), 0 ≤ A → 0 ≤ B → A ≤ a0 → B ≤ b0 →
    C * ((a0 ^ 2 - A ^ 2) * (b0 ^ 2 - B ^ 2)) ≤ (a0 * b0 - A * B) ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a0 b0 A B _ _ _ _
  rw [one_mul,← sub_nonneg]
  have h : (a0 * b0 - A * B)^2 - (a0^2 - A^2) * (b0^2 - B^2) =
      (a0 * B - b0 * A)^2 := by ring
  rw [h]
  exact sq_nonneg _

end SharpBounds

#print axioms SharpBounds.target_bound
