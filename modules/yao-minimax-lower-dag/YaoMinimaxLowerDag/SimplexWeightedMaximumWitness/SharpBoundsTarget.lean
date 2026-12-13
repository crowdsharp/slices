import YaoMinimaxLowerDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace YaoMinimaxLowerDag.SimplexWeightedMaximumWitness


theorem simplex_weighted_max_ok : YaoMinimaxLowerDag.Specs.SimplexWeightedMaximumWitnessSpec := by
  intro m w h hm hw hsum
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨j, ?_⟩
  calc
    (∑ i : Fin m, w i * h i) ≤ ∑ i : Fin m, w i * h j :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hw i)
    _ = h j := by rw [← Finset.sum_mul, hsum, one_mul]

end YaoMinimaxLowerDag.SimplexWeightedMaximumWitness
