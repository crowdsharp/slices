import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 12-Bonacci Perron–Frobenius Growth Constant r_12 (order k = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (12 + 1) - 2 * C ^ 12 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1999755500937/1000000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
