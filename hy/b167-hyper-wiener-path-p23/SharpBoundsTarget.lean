import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_23) (path P_23). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((23 * (23 ^ 2 - 1) * (23 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (12650) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
