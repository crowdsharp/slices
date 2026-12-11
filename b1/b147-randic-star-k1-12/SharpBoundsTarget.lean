import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,12}) (leaves n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (12 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (34641016151/10000000000) := by
  have hr : (34641016151/10000000000 : ℝ) ≤ Real.sqrt 12 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
