import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_9) (path P_9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((9 * (9 ^ 2 - 1) * (9 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (330) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
