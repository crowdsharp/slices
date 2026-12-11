import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Bernstein's trigonometric derivative inequality for pure degree `2` harmonics: `|-2a sin(2θ) + 2b cos(2θ)| ≤ C * √(a^2 + b^2)` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b θ : ℝ,
    |-2 * a * Real.sin (2 * θ) + 2 * b * Real.cos (2 * θ)| ≤ C * Real.sqrt (a ^ 2 + b ^ 2)

end SharpBounds

namespace SharpBounds
private theorem trig_pair (a b θ : ℝ) :
    |-a * Real.sin θ + b * Real.cos θ| ≤ Real.sqrt (a^2+b^2) := by
  have h := congrArg (fun t : ℝ => (a^2+b^2)*t) (Real.sin_sq_add_cos_sq θ)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [h,sq_nonneg (a*Real.cos θ+b*Real.sin θ)]

theorem target_bound : target_pred (2 : ℝ) := by

  refine ⟨by norm_num,?_⟩
  intro a b θ
  rw [show -2*a*Real.sin (2*θ)+2*b*Real.cos (2*θ) =
    2*(-a*Real.sin (2*θ)+b*Real.cos (2*θ)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (trig_pair a b (2*θ)) (by norm_num)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
