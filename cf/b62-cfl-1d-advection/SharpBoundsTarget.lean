import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- 1D upwind CFL stability condition: `∀ ν ∈ [0, C], ∀ θ, (1 - ν + ν cos θ)^2 + (ν sin θ)^2 ≤ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ν θ : ℝ, 0 ≤ ν → ν ≤ C →
    (1 - ν + ν * Real.cos θ) ^ 2 + (ν * Real.sin θ) ^ 2 ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro ν θ hn hn'
  have h : (1-ν+ν*Real.cos θ)^2+(ν*Real.sin θ)^2 =
      1-2*ν*(1-ν)*(1-Real.cos θ) := by
    linear_combination ν^2*(Real.sin_sq_add_cos_sq θ)
  rw [h]
  have he := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hn) (sub_nonneg.mpr hn'))
    (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith only [he]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
