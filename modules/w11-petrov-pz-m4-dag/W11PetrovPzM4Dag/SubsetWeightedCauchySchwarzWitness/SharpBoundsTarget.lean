import W11PetrovPzM4Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace W11PetrovPzM4Dag.SubsetWeightedCauchySchwarzWitness


theorem subset_weighted_cs_ok : W11PetrovPzM4Dag.Specs.SubsetWeightedCauchySchwarzWitnessSpec := by
  intro n w y S hw
  have hsq (i : Fin n) (_ : i ∈ S) :
      (w i * y i) ^ 2 ≤ w i * (w i * (y i) ^ 2) := by
    rw [mul_pow, pow_two (w i), mul_assoc]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg (y i))) hsq
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg (y i))))
    (Finset.sum_nonneg fun i _ => hw i))

end W11PetrovPzM4Dag.SubsetWeightedCauchySchwarzWitness
