import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,10}) (leaves n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (10 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (31622776601/10000000000) := by
  have hr : (31622776601/10000000000 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
