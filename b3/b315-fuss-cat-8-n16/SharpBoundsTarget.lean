import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- 8-ary Fuss–Catalan C^(8)_16 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (8 * 16) 16) : ℝ) / ((7 * 16 + 1) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (((Nat.choose (8 * 16) 16) : ℝ) / ((7 * 16 + 1) : ℝ)) = (826044435409399800:ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (826044435409399800) := by
  unfold target_pred
  rw [exact_value]
end SharpBounds

#print axioms SharpBounds.target_bound
