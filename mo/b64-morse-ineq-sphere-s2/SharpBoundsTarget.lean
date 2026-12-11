import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Weak Morse inequality on `S^2`: `c0 ≥ 1 ∧ c2 ≥ 1 ∧ c1 ≥ 0 → C ≤ c0 + c1 + c2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ c0 c1 c2 : ℕ, 1 ≤ c0 → 1 ≤ c2 → C ≤ ((c0 + c1 + c2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  intro a b c
  norm_cast
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
