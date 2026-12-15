import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 8-Bonacci Perron–Frobenius Growth Constant r_8 (order k = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (8 + 1) - 2 * C ^ 8 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (399206235947/200000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
