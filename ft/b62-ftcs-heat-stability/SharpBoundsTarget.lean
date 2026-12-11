import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SharpBounds

/-- FTCS 1D heat scheme stability threshold: `∀ r ∈ [0, C], ∀ θ, |1 - 2*r*(1 - cos θ)| ≤ 1` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ r θ : ℝ, 0 ≤ r → r ≤ C →
    |1 - 2 * r * (1 - Real.cos θ)| ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/2 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro r θ hr hr'
  have h := sub_nonneg.mpr (Real.cos_le_one θ)
  have h₀ := mul_nonneg (show 0≤2*r by positivity) h
  have h₁ : 2*r*(1-Real.cos θ) ≤ 2 := by
    have hr₂ : 2*r≤1 := by linarith
    have hc₂ : 1-Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    simpa using mul_le_mul hr₂ hc₂ h (show 0≤(1:ℝ) by norm_num)
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₀]⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
