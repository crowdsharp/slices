import W10GrussBox8x10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace W10GrussBox8x10Dag.WeightedCauchySchwarzCovarianceBoundWitness

theorem weighted_cs_cov_ok : Specs.WeightedCauchySchwarzCovarianceBoundWitnessSpec := by
  intro n w du dv hw hu hv
  have hnonneg : 0 ≤ ∑ i : Fin n, w i * (dv i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hcs : (∑ i : Fin n, w i * du i * dv i) ^ 2 ≤
      (∑ i : Fin n, w i * (du i) ^ 2) * (∑ i : Fin n, w i * (dv i) ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) ?_
    intro i _
    exact (show (w i * du i * dv i) ^ 2 = (w i * (du i) ^ 2) * (w i * (dv i) ^ 2) by ring).le
  have hsq : (∑ i : Fin n, w i * du i * dv i) ^ 2 ≤ ((80 : ℝ) / 4) ^ 2 := by
    calc
      _ ≤ _ := hcs
      _ ≤ ((64 : ℝ) / 4) * ((100 : ℝ) / 4) := mul_le_mul hu hv hnonneg (by norm_num)
      _ = _ := by norm_num
  rw [show (20 : ℝ) = 80 / 4 by norm_num]
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (80 : ℝ) / 4)).mp
  simpa only [sq_abs] using hsq

#print axioms weighted_cs_cov_ok
end W10GrussBox8x10Dag.WeightedCauchySchwarzCovarianceBoundWitness
