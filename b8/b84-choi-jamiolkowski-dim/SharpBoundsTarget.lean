import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Choi matrix dimension for qubit channels (`d = 2`): `d^2 = 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℕ := 2
  (∑ j ∈ Finset.range 9, (1 : ℕ)) = 9 ∧
  (C ≤ ((d ^ 2 : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
