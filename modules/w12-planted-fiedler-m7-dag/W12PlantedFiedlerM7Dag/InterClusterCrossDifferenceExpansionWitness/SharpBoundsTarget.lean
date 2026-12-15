import W12PlantedFiedlerM7Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W12PlantedFiedlerM7Dag.InterClusterCrossDifferenceExpansionWitness


theorem inter_cluster_exp_ok : W12PlantedFiedlerM7Dag.Specs.InterClusterCrossDifferenceExpansionWitnessSpec := by
  intro u v
  have row (i : Fin 7) :
      (∑ j : Fin 7, (u i - v j) ^ 2) =
        (7 : ℝ) * u i ^ 2 - (2 * u i) * (∑ j : Fin 7, v j) +
          (∑ j : Fin 7, v j ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have cross : (∑ i : Fin 7, (2 * u i) * (∑ j : Fin 7, v j)) =
      2 * (∑ i : Fin 7, u i) * (∑ j : Fin 7, v j) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, cross, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end W12PlantedFiedlerM7Dag.InterClusterCrossDifferenceExpansionWitness
