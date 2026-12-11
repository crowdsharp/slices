import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Euler characteristic of every odd sphere `S^{2k+1}` is zero (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, |1 + ((-1 : ℝ) ^ (2 * k + 1))| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro k
  norm_num [pow_mul,pow_add]
end SharpBounds

#print axioms SharpBounds.target_bound
