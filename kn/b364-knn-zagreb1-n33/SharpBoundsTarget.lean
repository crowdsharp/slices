import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Complete Bipartite K_{n,n} First Zagreb M₁(K_{n,n}) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * ((33 : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
theorem complete_bipartite_index_formula (m : ℕ) : (2 * m) * m^2 = 2 * m^3 := by ring

private theorem exact_index : 2 * ((33 : ℝ)^3) = (71874 : ℝ) := by norm_num

theorem target_bound : target_pred (71874 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (71874 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.complete_bipartite_index_formula
