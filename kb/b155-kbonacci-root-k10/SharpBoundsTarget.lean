import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 10-Bonacci Perron–Frobenius Growth Constant r_10 (order k = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (10 + 1) - 2 * C ^ 10 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (199901863271/100000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
