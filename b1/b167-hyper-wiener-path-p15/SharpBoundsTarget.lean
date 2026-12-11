import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_15) (path P_15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((15 * (15 ^ 2 - 1) * (15 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2380) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
