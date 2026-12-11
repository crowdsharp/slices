import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_22) (path P_22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((22 * (22 ^ 2 - 1) * (22 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (10626) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
