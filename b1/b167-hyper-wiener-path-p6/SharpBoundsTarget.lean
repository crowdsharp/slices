import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_6) (path P_6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((6 * (6 ^ 2 - 1) * (6 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (70) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
