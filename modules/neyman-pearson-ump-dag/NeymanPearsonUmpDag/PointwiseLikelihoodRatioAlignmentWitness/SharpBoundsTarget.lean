import NeymanPearsonUmpDag.Specs

namespace NeymanPearsonUmpDag.PointwiseLikelihoodRatioAlignmentWitness

theorem pointwise_lr_align_ok : Specs.PointwiseLikelihoodRatioAlignmentWitnessSpec := by
  intro p0 p1 star φ k hφ hφ' hstar hstar' hupper hlower
  rcases lt_trichotomy (k * p0) p1 with h | h | h
  · rw [hupper h]
    exact mul_nonneg (sub_nonneg.mpr hφ') (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · rw [hlower h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hφ) (sub_nonpos.mpr h.le)

#print axioms pointwise_lr_align_ok
end NeymanPearsonUmpDag.PointwiseLikelihoodRatioAlignmentWitness
