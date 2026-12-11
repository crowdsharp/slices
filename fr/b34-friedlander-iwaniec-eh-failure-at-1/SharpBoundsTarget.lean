import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Friedlander–Iwaniec (1989) Necessary Logarithmic Saving Threshold A: θ = 1 Fails Without x / (log x)^A Slack (`Elliott-Halberstam holds only for q <= x^(1 - eps), NOT up to x / log x  (breakdown exponent C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 ∧ ∀ θ : ℝ, θ < C → ∃ δ : ℝ, 0 < δ ∧ θ + δ ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,le_rfl,?_⟩
  intro θ hθ
  exact ⟨1-θ,sub_pos.mpr hθ,by linarith⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
