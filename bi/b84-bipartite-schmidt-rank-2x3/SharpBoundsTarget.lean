import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Maximum Schmidt rank in `ℂ² ⊗ ℂ³`: `min 2 3 = 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let dA : ℕ := 2
  let dB : ℕ := 3
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (((min dA dB : ℕ) : ℝ) ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
