import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial

namespace SharpBounds

/-- Johnson Graph J(n, 3) Edge Count at n = 10 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 : ℝ) * ((10 : ℝ) - 3) * ((Nat.choose 10 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1260) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
