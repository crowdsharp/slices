import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Forgotten Index F(K_n) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((34 : ℝ) * (((34 : ℝ) - 1) ^ 3))

end SharpBounds

namespace SharpBounds
theorem complete_graph_forgotten_index (m : ℕ) :
    (∑ i : Fin m, ((SimpleGraph.completeGraph (Fin m)).degree i)^3) = m * (m - 1)^3 := by
  simp [nsmul_eq_mul]

private theorem exact_forgotten_index :
    (34 : ℝ) * (((34 : ℝ) - 1)^3) = (1221858 : ℝ) := by norm_num

theorem target_bound : target_pred (1221858 : ℝ) := by
  unfold target_pred
  rw [exact_forgotten_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1221858 : ℝ) := by
  simpa only [target_pred, exact_forgotten_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.complete_graph_forgotten_index
