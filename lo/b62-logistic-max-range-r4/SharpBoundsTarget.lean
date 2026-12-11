import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Logistic map self-mapping threshold on `[0, 1]`: `∀ x ∈ [0, 1], C * x * (1 - x) ≤ 1` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → C * x * (1 - x) ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  intro x hx hy
  nlinarith only [sq_nonneg (x-1/2)]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
