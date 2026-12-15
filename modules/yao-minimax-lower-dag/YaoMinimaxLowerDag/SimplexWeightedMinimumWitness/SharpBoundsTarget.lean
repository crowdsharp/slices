import YaoMinimaxLowerDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace YaoMinimaxLowerDag.SimplexWeightedMinimumWitness

theorem simplex_weighted_min_ok : Specs.SimplexWeightedMinimumWitnessSpec := by
  classical
  intro m w g hm hw hsum
  have hi : (Finset.univ.image g).Nonempty :=
    ⟨g ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i, -, hi'⟩ := Finset.mem_image.mp (Finset.min'_mem _ hi)
  refine ⟨i, ?_⟩
  calc
    g i = ∑ j, w j * g i := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hi' ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) (hw j)

#print axioms simplex_weighted_min_ok
end YaoMinimaxLowerDag.SimplexWeightedMinimumWitness
