import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 5-Bonacci Perron–Frobenius Growth Constant r_5 (order k = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (5 + 1) - 2 * C ^ 5 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (393189647329/200000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
