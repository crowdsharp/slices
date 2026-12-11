import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Symmetric Division Deg SDD(K_n) at n = 18 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((18 : ℝ) * ((18 : ℝ) - 1))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (306) := by
  unfold target_pred
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
