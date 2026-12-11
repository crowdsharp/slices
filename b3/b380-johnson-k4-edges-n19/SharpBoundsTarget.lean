import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial

namespace SharpBounds

/-- Johnson Graph J(n, 4) Edge Count at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * ((19 : ℝ) - 4) * ((Nat.choose 19 4) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (116280) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
