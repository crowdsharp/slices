import W12PlantedFiedlerM3Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W12PlantedFiedlerM3Dag.InterClusterCrossDifferenceExpansionWitness


theorem inter_cluster_exp_ok : W12PlantedFiedlerM3Dag.Specs.InterClusterCrossDifferenceExpansionWitnessSpec := by
  intro u v
  have row (i : Fin 3) :
      (∑ j : Fin 3, (u i - v j) ^ 2) =
        (3 : ℝ) * u i ^ 2 - (2 * u i) * (∑ j : Fin 3, v j) +
          (∑ j : Fin 3, v j ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have cross : (∑ i : Fin 3, (2 * u i) * (∑ j : Fin 3, v j)) =
      2 * (∑ i : Fin 3, u i) * (∑ j : Fin 3, v j) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, cross, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end W12PlantedFiedlerM3Dag.InterClusterCrossDifferenceExpansionWitness
