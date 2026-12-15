import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Johnson Graph J(n, 3) Edge Count at n = 27 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 : ℝ) * ((27 : ℝ) - 3) * ((Nat.choose 27 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds
theorem johnson_edge_count_by_union : 6 * Nat.choose 27 4 = 105300 := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

private theorem exact_index : (3 : ℝ) * ((27 : ℝ) - 3) * ((Nat.choose 27 3) : ℝ) / 2 = (105300 : ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (105300 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (105300 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.johnson_edge_count_by_union
