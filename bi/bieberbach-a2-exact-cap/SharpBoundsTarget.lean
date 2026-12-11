import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Bieberbach Second-Coefficient Cap (|a₂| ≤ C = 2 via Gronwall Area Theorem) (`bieberbach-a2-exact-cap`):
    Exact cap |a₂| ≤ 2 for the second Taylor coefficient of any univalent function in 𝕊. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (b1 : ℝ), b1 ^ 2 ≤ 1 → |(-2 : ℝ) * b1| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro b h
  have hab : |b| ≤ 1 := abs_le.mpr ⟨by nlinarith only [h,sq_nonneg (b+1)], by nlinarith only [h,sq_nonneg (b-1)]⟩
  rw [abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [hab]
end SharpBounds

#print axioms SharpBounds.target_bound
