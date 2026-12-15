import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Complete Bipartite K_{n,n} Second Zagreb M₂(K_{n,n}) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((33 : ℝ) ^ 4)

end SharpBounds

namespace SharpBounds
theorem complete_bipartite_index_formula (m : ℕ) : m^2 * (m * m) = m^4 := by ring

private theorem exact_index : (33 : ℝ)^4 = (1185921 : ℝ) := by norm_num

theorem target_bound : target_pred (1185921 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1185921 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.complete_bipartite_index_formula
