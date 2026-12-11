import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_12) (path P_12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((12 * (12 ^ 2 - 1) * (12 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1001) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
