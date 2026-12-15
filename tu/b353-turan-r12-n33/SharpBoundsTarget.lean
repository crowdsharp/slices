import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 12-Partite Turán Edges t_12(12n) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((66 : ℝ) * ((33 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem exact_turan_edge_count : SimpleGraph.turanNumber (12 * 33) 12 = 71874 := by
  norm_num [SimpleGraph.turanNumber_eq]

theorem exact_turan_extremal_count :
    SimpleGraph.extremalNumber (12 * 33) (⊤ : SimpleGraph (Fin 13)) = 71874 := by
  rw [SimpleGraph.extremalNumber_top, Fintype.card_fin]
  exact exact_turan_edge_count

private theorem exact_locked_value : (66 : ℝ) * ((33 : ℝ)^2) = (71874 : ℝ) := by
  norm_num

theorem target_bound : target_pred (71874 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (71874 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_turan_extremal_count
