import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_7) (path P_7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((7 * (7 ^ 2 - 1) * (7 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (126) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
