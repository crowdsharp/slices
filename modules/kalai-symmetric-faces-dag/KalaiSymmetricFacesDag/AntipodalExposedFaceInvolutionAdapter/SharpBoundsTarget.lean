import KalaiSymmetricFacesDag.Specs

open scoped Classical

namespace KalaiSymmetricFacesDag.AntipodalExposedFaceInvolutionAdapter


theorem antipodal_face_involution_ok : KalaiSymmetricFacesDag.Specs.AntipodalExposedFaceInvolutionAdapterSpec := by
  intro d P hP F hF
  obtain ⟨⟨x, hx⟩, w, rfl⟩ := hF
  refine ⟨⟨-x, ?_⟩, -w, ?_⟩
  · simpa only [Set.mem_ofPred_eq, neg_neg] using hx
  · ext z
    constructor
    · intro hz
      refine ⟨(hP z).mpr hz.1, ?_⟩
      intro y hy
      have h := hz.2 (-y) ((hP y).mp hy)
      simpa only [Pi.neg_apply, neg_mul, mul_neg] using h
    · intro hz
      refine ⟨(hP z).mp hz.1, ?_⟩
      intro y hy
      have h := hz.2 (-y) ((hP y).mp hy)
      simpa only [Pi.neg_apply, neg_mul, mul_neg, neg_neg] using h

end KalaiSymmetricFacesDag.AntipodalExposedFaceInvolutionAdapter
