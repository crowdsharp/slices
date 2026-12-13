import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hockey-Stick Column 10 Sum through n = 37 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 10 37, ((Nat.choose k 10) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_column_sum :
    (∑ k ∈ Finset.Icc 10 37, ((Nat.choose k 10) : ℝ)) = (1203322288 : ℝ) := by
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (1203322288 : ℝ) := by
  unfold target_pred
  rw [exact_column_sum]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1203322288 : ℝ) := by
  simpa only [target_pred, exact_column_sum] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
