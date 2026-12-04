import TwinJacobsthal.Pass96VCells

namespace TwinJacobsthal.Pass96

theorem VBand.both {z : ℝ} (h : VBand z) :
    (2030790/1000000 ≤ sieveV z*(Real.log z)^2 ∧
      sieveV z*(Real.log z)^2 ≤ 2518824/1000000) ∧
    (2030790/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧
      sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000) := by
  have hm := mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg (Real.log z))
  exact ⟨⟨h.1.trans hm,h.2⟩,⟨h.1,hm.trans h.2⟩⟩

end TwinJacobsthal.Pass96
