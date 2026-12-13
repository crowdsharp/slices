import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 11-Partite Turán Edges t_11(11n) at n = 31 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((55 : ℝ) * ((31 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem exact_turan_edge_count : SimpleGraph.turanNumber (11 * 31) 11 = 52855 := by
  norm_num [SimpleGraph.turanNumber_eq]

theorem exact_turan_extremal_count :
    SimpleGraph.extremalNumber (11 * 31) (⊤ : SimpleGraph (Fin 12)) = 52855 := by
  rw [SimpleGraph.extremalNumber_top, Fintype.card_fin]
  exact exact_turan_edge_count

private theorem exact_locked_value : (55 : ℝ) * ((31 : ℝ)^2) = (52855 : ℝ) := by
  norm_num

theorem target_bound : target_pred (52855 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (52855 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_turan_extremal_count
