import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n = 14 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((14 : ℝ) ^ 3) * ((2 : ℝ) ^ (14 - 1)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (22478848) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
