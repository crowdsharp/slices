import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 13-Bonacci Perron–Frobenius Growth Constant r_13 (order k = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (3 / 2 : ℝ) < C ∧ C < 2 ∧ C ^ (13 + 1) - 2 * C ^ 13 + 1 ≤ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1999877832711/1000000000000 : ℝ) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
