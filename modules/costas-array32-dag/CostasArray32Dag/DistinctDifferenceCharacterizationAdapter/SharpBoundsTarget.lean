import CostasArray32Dag.Specs
import Mathlib.Data.Finset.Prod

namespace CostasArray32Dag.DistinctDifferenceCharacterizationAdapter

theorem lag_diff_inj_costas32_ok : Specs.DistinctDifferenceCharacterizationAdapterSpec := by
  classical
  intro π _ h
  change ((Finset.univ.filter (fun p : Fin 32 × Fin 32 => p.1 < p.2)).image
    (fun p => (p.2.val - p.1.val, (π p.2 : ℤ) - (π p.1 : ℤ)))).card = 496
  rw [Finset.card_image_of_injOn]
  · rw [← Finset.univ_product_univ, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
    decide
  · intro a ha b hb hab
    obtain ⟨h₁, h₂⟩ := h _ _ _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (congrArg Prod.fst hab) (congrArg Prod.snd hab)
    exact Prod.ext h₁ h₂

#print axioms lag_diff_inj_costas32_ok
end CostasArray32Dag.DistinctDifferenceCharacterizationAdapter
