import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,16}) (leaves n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (16 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  have hr : (4 : ℝ) ≤ Real.sqrt 16 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
