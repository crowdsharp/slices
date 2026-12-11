import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(5·14, 14) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (5 * 14) 14) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (193253756909160) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
