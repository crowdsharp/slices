import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_24) (path P_24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((24 * (24 ^ 2 - 1) * (24 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (14950) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
