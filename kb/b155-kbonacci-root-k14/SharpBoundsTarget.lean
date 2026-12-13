import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 14-Bonacci Perron–Frobenius Growth Constant r_14 (order k = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (14 + 1) - 2 * C ^ 14 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1999938938749/1000000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
