import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- 8-ary Fuss–Catalan C^(8)_4 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (8 * 4) 4) : ℝ) / ((7 * 4 + 1) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (((Nat.choose (8 * 4) 4) : ℝ) / ((7 * 4 + 1) : ℝ)) = (1240:ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (1240) := by
  unfold target_pred
  rw [exact_value]
end SharpBounds

#print axioms SharpBounds.target_bound
