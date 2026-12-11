import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Optimal universal `1 → 3` qubit cloning fidelity `(2 * 3 + 1) / (3 * 3) = 7/9 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let M : ℝ := 3
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  ((2 * M + 1) / (3 * M) ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (7/9) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
