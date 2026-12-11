import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_18) (path P_18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((18 * (18 ^ 2 - 1) * (18 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4845) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
