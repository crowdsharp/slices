import W12PlantedFiedlerM6Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W12PlantedFiedlerM6Dag.IntraClusterPairwiseVarianceIdentityWitness


theorem intra_cluster_var_ok : W12PlantedFiedlerM6Dag.Specs.IntraClusterPairwiseVarianceIdentityWitnessSpec := by
  intro w
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have row (i : Fin 6) :
        (∑ j : Fin 6, (w i - w j) ^ 2) =
          (6 : ℝ) * w i ^ 2 - (2 * w i) * (∑ j : Fin 6, w j) +
            (∑ j : Fin 6, w j ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have cross : (∑ i : Fin 6, (2 * w i) * (∑ j : Fin 6, w j)) =
        2 * (∑ i : Fin 6, w i) ^ 2 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
    simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, cross, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring

end W12PlantedFiedlerM6Dag.IntraClusterPairwiseVarianceIdentityWitness
