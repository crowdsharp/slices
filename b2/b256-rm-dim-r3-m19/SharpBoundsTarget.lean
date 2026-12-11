import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Reed–Muller Dimension dim RM(3, 19) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ i ∈ Finset.range (3 + 1), ((Nat.choose 19 i) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1160) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
