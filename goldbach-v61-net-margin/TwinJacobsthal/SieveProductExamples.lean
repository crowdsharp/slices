import TwinJacobsthal.SieveProductLimits
import TwinJacobsthal.SieveProductEndpoints

namespace TwinJacobsthal
noncomputable section

theorem sieveV_cutoff_five : sieveV 5 = 1 ∧ sieveVInclusive 5 = 3 / 5 := by
  norm_num [sieveV, sieveVInclusive, sieveVPartialProduct, sieveVFactorNat,
    Finset.prod_range_succ]

theorem sieveV_cutoff_six : sieveV 6 = 3 / 5 ∧ sieveVInclusive 6 = 3 / 5 := by
  norm_num [sieveV, sieveVInclusive, sieveVPartialProduct, sieveVFactorNat,
    Finset.prod_range_succ]

theorem sieveV_cutoff_seven : sieveV 7 = 3 / 5 ∧ sieveVInclusive 7 = 3 / 7 := by
  norm_num [sieveV, sieveVInclusive, sieveVPartialProduct, sieveVFactorNat,
    Finset.prod_range_succ]

/-- Small exact product used only to sharpen the proved elementary upper bound. -/
theorem twinPrimePartialProduct_nineteen :
    twinPrimePartialProduct 19 = 2807805 / 4194304 := by
  norm_num [twinPrimePartialProduct, twinPrimeFactorNat, twinLocalFactor,
    Finset.prod_range_succ]

/-- Uniform but non-sharp: the manuscript's stronger constant remains separate. -/
theorem sieveV_log_sq_le_elementary {z : ℝ} (hz : 19 ≤ z) :
    sieveV z * (Real.log z)^2 ≤ 81 / 10 := by
  have hN : 19 ≤ ⌈z⌉₊ := by
    have : (19 : ℝ) ≤ (⌈z⌉₊ : ℕ) := hz.trans (Nat.le_ceil z)
    exact_mod_cast this
  have hh := sieveV_log_sq_le_partial (by linarith : 3 < z) 19 hN
  rw [twinPrimePartialProduct_nineteen] at hh
  linarith

end
end TwinJacobsthal
