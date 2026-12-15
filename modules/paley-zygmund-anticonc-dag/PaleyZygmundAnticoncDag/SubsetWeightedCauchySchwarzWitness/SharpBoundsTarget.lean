import PaleyZygmundAnticoncDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace PaleyZygmundAnticoncDag.SubsetWeightedCauchySchwarzWitness


theorem subset_weighted_cs_ok : PaleyZygmundAnticoncDag.Specs.SubsetWeightedCauchySchwarzWitnessSpec := by
  intro n p Z S hp
  have hn (i : Fin n) : 0 ≤ p i * Z i ^ 2 := mul_nonneg (hp i) (sq_nonneg _)
  calc
    _ ≤ (∑ i ∈ S, p i) * (∑ i ∈ S, p i * Z i ^ 2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => hp i) (fun i _ => hn i)
      intro i _
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i))
      (Finset.sum_nonneg fun i _ => hp i)

end PaleyZygmundAnticoncDag.SubsetWeightedCauchySchwarzWitness
