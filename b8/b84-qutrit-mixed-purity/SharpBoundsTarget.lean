import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimum purity of any qutrit state: `p₁ + p₂ + p₃ = 1 → C ≤ p₁^2 + p₂^2 + p₃^2` (`C = 1/3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p₁ p₂ p₃ : ℝ, p₁ + p₂ + p₃ = 1 → C ≤ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/3) := by
  intro a b c h
  nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),congrArg (fun x:ℝ => x^2) h]
end SharpBounds

#print axioms SharpBounds.target_bound
