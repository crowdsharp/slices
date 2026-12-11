import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_20) (path P_20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((20 * (20 ^ 2 - 1) * (20 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (7315) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
