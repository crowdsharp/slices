import W12PlantedFiedlerM8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W12PlantedFiedlerM8Dag.InterClusterCrossDifferenceExpansionWitness


theorem inter_cluster_exp_ok : W12PlantedFiedlerM8Dag.Specs.InterClusterCrossDifferenceExpansionWitnessSpec := by
  intro u v
  have row (i : Fin 8) :
      (∑ j : Fin 8, (u i - v j) ^ 2) =
        (8 : ℝ) * u i ^ 2 - (2 * u i) * (∑ j : Fin 8, v j) +
          (∑ j : Fin 8, v j ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have cross : (∑ i : Fin 8, (2 * u i) * (∑ j : Fin 8, v j)) =
      2 * (∑ i : Fin 8, u i) * (∑ j : Fin 8, v j) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, cross, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end W12PlantedFiedlerM8Dag.InterClusterCrossDifferenceExpansionWitness
