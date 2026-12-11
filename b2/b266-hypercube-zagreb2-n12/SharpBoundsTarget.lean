import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n = 12 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((12 : ℝ) ^ 3) * ((2 : ℝ) ^ (12 - 1)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3538944) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
