import DobrushinMarkovMixingDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace DobrushinMarkovMixingDag.NonnegativeMatrixL1ContractionWitness


theorem nonneg_l1_contr_ok : DobrushinMarkovMixingDag.Specs.NonnegativeMatrixL1ContractionWitnessSpec := by
  intro n Q δ c hQ hrow
  calc
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, |δ i| * Q i j := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hQ i j)]
    _ = ∑ i : Fin n, |δ i| * (∑ j : Fin n, Q i j) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by rw [Finset.mul_sum]; simp only [hrow, mul_comm]

end DobrushinMarkovMixingDag.NonnegativeMatrixL1ContractionWitness
