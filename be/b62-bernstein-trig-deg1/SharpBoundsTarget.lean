import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SharpBounds

/-- Bernstein's trigonometric derivative inequality at degree `1`: `| -a sin θ + b cos θ | ≤ C * √(a^2 + b^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b θ : ℝ,
    |-a * Real.sin θ + b * Real.cos θ| ≤ C * Real.sqrt (a ^ 2 + b ^ 2)

end SharpBounds

namespace SharpBounds
private theorem trig_pair (a b θ : ℝ) :
    |-a * Real.sin θ + b * Real.cos θ| ≤ Real.sqrt (a^2+b^2) := by
  have h := congrArg (fun t : ℝ => (a^2+b^2)*t) (Real.sin_sq_add_cos_sq θ)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith only [h,sq_nonneg (a*Real.cos θ+b*Real.sin θ)]

theorem target_bound : target_pred (1 : ℝ) := by

  refine ⟨by norm_num,?_⟩
  intro a b θ
  simpa only [one_mul] using trig_pair a b θ
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
