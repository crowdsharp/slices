import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,24}) (leaves n = 24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (24 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9797958971/2000000000) := by
  have hr : (9797958971/2000000000 : ℝ) ≤ Real.sqrt 24 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
