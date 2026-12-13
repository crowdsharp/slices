import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 2-Bonacci Perron–Frobenius Growth Constant r_2 (order k = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (2 + 1) - 2 * C ^ 2 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1618033988749/1000000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
