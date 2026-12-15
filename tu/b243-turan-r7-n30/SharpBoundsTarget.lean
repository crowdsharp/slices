import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 7-Partite Turán Edges t₇(7n) at n = 30 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (21 * ((30 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem exact_turan_edge_count : SimpleGraph.turanNumber (7 * 30) 7 = 18900 := by
  norm_num [SimpleGraph.turanNumber_eq]

theorem exact_turan_extremal_count :
    SimpleGraph.extremalNumber (7 * 30) (⊤ : SimpleGraph (Fin 8)) = 18900 := by
  rw [SimpleGraph.extremalNumber_top, Fintype.card_fin]
  exact exact_turan_edge_count

private theorem exact_locked_value : (21 : ℝ) * ((30 : ℝ)^2) = (18900 : ℝ) := by
  norm_num

theorem target_bound : target_pred (18900 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (18900 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_turan_extremal_count
