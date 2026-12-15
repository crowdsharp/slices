import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 7-Bonacci Perron–Frobenius Growth Constant r_7 (order k = 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (7 + 1) - 2 * C ^ 7 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (398392839321/200000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
