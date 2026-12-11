import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_16) (path P_16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((16 * (16 ^ 2 - 1) * (16 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3060) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
