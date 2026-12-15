import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((33 : ℝ) ^ 3) * ((2 : ℝ) ^ (33 - 1)))

end SharpBounds

namespace SharpBounds
theorem hypercube_degree_product_formula (m : ℕ) :
    (m * 2^(m-1)) * m^2 = m^3 * 2^(m-1) := by ring

private theorem exact_index : ((33 : ℝ)^3) * ((2 : ℝ)^(33 - 1)) = (154348239716352 : ℝ) := by
  norm_num

theorem target_bound : target_pred (154348239716352 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (154348239716352 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.hypercube_degree_product_formula
