import DpAdaptiveCompositionDag.Specs

open scoped Classical

namespace DpAdaptiveCompositionDag.ClampedSecondStageFiberBoundWitness


theorem clamped_second_stage_ok : DpAdaptiveCompositionDag.Specs.ClampedSecondStageFiberBoundWitnessSpec := by
  intro a b e d _ ha hb he hd hbound
  refine ⟨le_min zero_le_one (mul_nonneg he hb), min_le_left _ _, min_le_right _ _, ?_⟩
  rcases le_total 1 (e * b) with h | h
  · rw [min_eq_left h]
    exact ha.trans (le_add_of_nonneg_right hd)
  · rwa [min_eq_right h]

end DpAdaptiveCompositionDag.ClampedSecondStageFiberBoundWitness
