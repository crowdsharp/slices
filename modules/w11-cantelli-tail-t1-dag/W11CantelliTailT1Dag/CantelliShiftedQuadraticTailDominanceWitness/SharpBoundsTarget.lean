import W11CantelliTailT1Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace W11CantelliTailT1Dag.CantelliShiftedQuadraticTailDominanceWitness

open Specs

theorem cantelli_quad_dom_ok : CantelliShiftedQuadraticTailDominanceWitnessSpec := by
  intro n w x hw
  let S := Finset.univ.filter (fun i : Fin n => (1 : ℝ) ≤ x i)
  change (4 : ℝ) * (∑ i ∈ S, w i) ≤ _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, w i * ((1 : ℝ) * x i + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hx := (Finset.mem_filter.mp hi).2
      have hq : (2 : ℝ) ≤ (1 : ℝ) * x i + 1 := by linarith only [hx]
      have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hq])).mpr hq
      norm_num at hsq
      rw [mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hsq) (hw i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

#print axioms cantelli_quad_dom_ok

end W11CantelliTailT1Dag.CantelliShiftedQuadraticTailDominanceWitness
