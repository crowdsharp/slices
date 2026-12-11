import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Degree-3 Nonnegative Cosine Polynomial Zero-Free Pole Ratio c₀ / (c₁ − c₀) ≤ C (< 3) (`inf{c0 / (c1 - c0) : c0 + c1*cos(t) + c2*cos(2t) + c3*cos(3t) >= 0, c1 > c0 > 0} <= C  (3 -> 26/9)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ c0 c1 c2 c3 : ℚ, 0 < c0 ∧ c0 < c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ (∀ θ : ℝ, 0 ≤ (c0 : ℝ) + (c1 : ℝ) * Real.cos θ + (c2 : ℝ) * Real.cos (2 * θ) + (c3 : ℝ) * Real.cos (3 * θ)) ∧ ((26 : ℝ) / 9 ≤ ((c0 : ℝ) / ((c1 : ℝ) - (c0 : ℝ)))) ∧ (((c0 : ℝ) / ((c1 : ℝ) - (c0 : ℝ))) ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (26/9 : ℝ) := by
  refine ⟨13/2,35/4,5/2,1/4,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num,by norm_num⟩
  intro θ
  push_cast
  rw [Real.cos_two_mul, Real.cos_three_mul]
  calc
    0 ≤ (1 + Real.cos θ) * (Real.cos θ + 2)^2 :=
      mul_nonneg (by linarith [Real.neg_one_le_cos θ]) (sq_nonneg _)
    _ = _ := by ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
