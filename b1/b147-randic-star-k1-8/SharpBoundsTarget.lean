import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,8}) (leaves n = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (8 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (28284271247/10000000000) := by
  have hr : (28284271247/10000000000 : ℝ) ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
