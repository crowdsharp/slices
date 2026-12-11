import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_26) (path P_26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((26 * (26 ^ 2 - 1) * (26 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (20475) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
