import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 10-ary Hamming Ball Volume V_10(10, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (9 : ℝ) * (10 : ℝ) + ((9 : ℝ) ^ 2) * ((Nat.choose 10 2) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3736) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
