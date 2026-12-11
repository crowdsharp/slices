import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- 4D Chern–Gauss–Bonnet Euler characteristic on `S^4`: `1 + (-1)^4 ≥ C` (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℕ := 4
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (C ≤ 1 + ((-1 : ℝ) ^ d))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
