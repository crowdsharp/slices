import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Euler characteristic of every even sphere `S^{2k}`: `1 + (-1)^(2*k) ≥ C` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, C ≤ 1 + ((-1 : ℝ) ^ (2 * k))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  intro k
  norm_num [pow_mul,pow_add]
end SharpBounds

#print axioms SharpBounds.target_bound
