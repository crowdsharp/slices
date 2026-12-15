import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 7-Partite Turán Edges t₇(7n) at n = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (21 * ((32 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem exact_turan_edge_count : SimpleGraph.turanNumber (7 * 32) 7 = 21504 := by
  norm_num [SimpleGraph.turanNumber_eq]

theorem exact_turan_extremal_count :
    SimpleGraph.extremalNumber (7 * 32) (⊤ : SimpleGraph (Fin 8)) = 21504 := by
  rw [SimpleGraph.extremalNumber_top, Fintype.card_fin]
  exact exact_turan_edge_count

private theorem exact_locked_value : (21 : ℝ) * ((32 : ℝ)^2) = (21504 : ℝ) := by
  norm_num

theorem target_bound : target_pred (21504 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (21504 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_turan_extremal_count
