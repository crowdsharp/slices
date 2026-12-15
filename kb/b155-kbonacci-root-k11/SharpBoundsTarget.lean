import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 11-Bonacci Perron–Frobenius Growth Constant r_11 (order k = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (11 + 1) - 2 * C ^ 11 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (999755200989/500000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
