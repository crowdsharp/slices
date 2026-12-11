import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_8) (path P_8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((8 * (8 ^ 2 - 1) * (8 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (210) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
