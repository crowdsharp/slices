import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_21) (path P_21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((21 * (21 ^ 2 - 1) * (21 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8855) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
