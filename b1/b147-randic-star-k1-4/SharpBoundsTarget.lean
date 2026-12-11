import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,4}) (leaves n = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (4 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  have hr : (2 : ℝ) ≤ Real.sqrt 4 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
