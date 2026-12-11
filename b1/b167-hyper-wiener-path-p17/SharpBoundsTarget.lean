import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_17) (path P_17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((17 * (17 ^ 2 - 1) * (17 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3876) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
