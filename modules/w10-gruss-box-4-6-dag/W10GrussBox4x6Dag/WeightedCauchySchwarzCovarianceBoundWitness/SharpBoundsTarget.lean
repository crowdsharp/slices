import W10GrussBox4x6Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10GrussBox4x6Dag.WeightedCauchySchwarzCovarianceBoundWitness


theorem weighted_cs_cov_ok : W10GrussBox4x6Dag.Specs.WeightedCauchySchwarzCovarianceBoundWitnessSpec := by
  intro n w u v hw hu hv
  have upper (i : Fin n) :
      (48 : ℝ) * (w i * u i * v i) ≤ 36 * (w i * u i ^ 2) + 16 * (w i * v i ^ 2) := by
    nlinarith only [mul_nonneg (hw i) (sq_nonneg ((6 : ℝ) * u i - 4 * v i))]
  have lower (i : Fin n) :
      (-48 : ℝ) * (w i * u i * v i) ≤ 36 * (w i * u i ^ 2) + 16 * (w i * v i ^ 2) := by
    nlinarith only [mul_nonneg (hw i) (sq_nonneg ((6 : ℝ) * u i + 4 * v i))]
  have hupper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  have hlower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hupper hlower
  apply abs_le.mpr
  constructor
  · linarith only [hlower, hu, hv]
  · linarith only [hupper, hu, hv]

end W10GrussBox4x6Dag.WeightedCauchySchwarzCovarianceBoundWitness
