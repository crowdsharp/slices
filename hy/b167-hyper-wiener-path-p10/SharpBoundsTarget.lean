import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_10) (path P_10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((10 * (10 ^ 2 - 1) * (10 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (495) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
