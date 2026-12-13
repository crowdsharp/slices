import W11PetrovPzM11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W11PetrovPzM11Dag.SubsetWeightedCauchySchwarzWitness

theorem subset_weighted_cs_ok : W11PetrovPzM11Dag.Specs.SubsetWeightedCauchySchwarzWitnessSpec := by
  intro n w y S hw
  have hcs : (∑ i ∈ S, w i * y i) ^ 2 ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, w i * (y i) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring1))
  apply hcs.trans
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => hw i)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

#print axioms subset_weighted_cs_ok

end W11PetrovPzM11Dag.SubsetWeightedCauchySchwarzWitness
