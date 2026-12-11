import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,14}) (leaves n = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (14 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (37416573867/10000000000) := by
  have hr : (37416573867/10000000000 : ℝ) ≤ Real.sqrt 14 := Real.le_sqrt_of_sq_le (by norm_num)
  exact hr
end SharpBounds

#print axioms SharpBounds.target_bound
