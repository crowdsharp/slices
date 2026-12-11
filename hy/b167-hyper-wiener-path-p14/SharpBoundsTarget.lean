import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_14) (path P_14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((14 * (14 ^ 2 - 1) * (14 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1820) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
