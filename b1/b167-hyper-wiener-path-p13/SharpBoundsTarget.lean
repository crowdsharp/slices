import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_13) (path P_13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((13 * (13 ^ 2 - 1) * (13 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1365) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
