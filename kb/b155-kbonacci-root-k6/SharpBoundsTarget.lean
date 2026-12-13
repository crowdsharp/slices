import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 6-Bonacci Perron–Frobenius Growth Constant r_6 (order k = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (6 + 1) - 2 * C ^ 6 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (61986963857/31250000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
