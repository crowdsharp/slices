import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Optimal universal `1 → M` qubit cloning fidelity at `M = 2`: `(2*M + 1) / (3*M) = 5/6 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let M : ℝ := 2
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  ((2 * M + 1) / (3 * M) ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5/6) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
