import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_3) (path P_3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((3 * (3 ^ 2 - 1) * (3 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
