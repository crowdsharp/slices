import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Hyper-Wiener Index WW(P_27) (path P_27). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((27 * (27 ^ 2 - 1) * (27 + 2)) / 24 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (23751) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
