import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n First Zagreb Index M₁(K_n) at n = 31 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((31 : ℝ) * (((31 : ℝ) - 1) ^ 2))

end SharpBounds

namespace SharpBounds
theorem complete_graph_first_zagreb (m : ℕ) :
    (∑ i : Fin m, ((SimpleGraph.completeGraph (Fin m)).degree i)^2) = m * (m - 1)^2 := by
  simp [nsmul_eq_mul]

private theorem exact_index :
    (31 : ℝ) * ((31 : ℝ) - 1)^2 = (27900 : ℝ) := by norm_num

theorem target_bound : target_pred (27900 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (27900 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.complete_graph_first_zagreb
