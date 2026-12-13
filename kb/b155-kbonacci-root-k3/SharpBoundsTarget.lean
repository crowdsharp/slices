import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 3-Bonacci Perron–Frobenius Growth Constant r_3 (order k = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (3 + 1) - 2 * C ^ 3 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (919643377607/500000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
