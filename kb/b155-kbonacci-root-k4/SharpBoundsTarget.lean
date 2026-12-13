import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 4-Bonacci Perron–Frobenius Growth Constant r_4 (order k = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (4 + 1) - 2 * C ^ 4 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (963780987741/500000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
