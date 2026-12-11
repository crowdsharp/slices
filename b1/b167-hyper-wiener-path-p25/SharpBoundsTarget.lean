import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_25) (path P_25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((25 * (25 ^ 2 - 1) * (25 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (17550) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
