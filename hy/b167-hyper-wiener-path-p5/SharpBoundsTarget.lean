import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_5) (path P_5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((5 * (5 ^ 2 - 1) * (5 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (35) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
