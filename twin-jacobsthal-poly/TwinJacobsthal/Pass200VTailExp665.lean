import TwinJacobsthal.Pass199VContinuation
import TwinJacobsthal.Pass172MiddleVBridge
import TwinJacobsthal.Pass173PrimeLog
import BrunTitchmarsh.GlobalStrongBounds

/-! Combine the verified finite range and analytic ray with a supplied middle bound. -/

namespace TwinJacobsthal.Pass200

/-- Glue theorem: combining `Pass199.v_band_finite_or_tail` with any proof of the upper bound on
`(21,400,000, exp(66.5)+1)` and `[exp(66.5)+1, exp(155.1)+1)` closes Lemma 3.2(1) for ALL `z ≥ 19`! -/
theorem v_band_all_ge_19_of_mid_gap
    (hMid : ∀ z : ℝ, 21400000 < z → z < Real.exp (1551 / 10) + 1 →
      sieveV z * (Real.log z) ^ 2 ≤ 2518824 / 1000000)
    {z : ℝ} (hz : 19 ≤ z) : Pass96.VBand z := by
  by_cases hlo : z ≤ 21400000
  · exact Pass199.v_band_finite_or_tail hz (Or.inl hlo)
  · by_cases hhi : Real.exp (1551 / 10) + 1 ≤ z
    · exact Pass199.v_band_finite_or_tail hz (Or.inr hhi)
    · exact ⟨(Pass100.lower_both_global hz).2, hMid z (lt_of_not_ge hlo) (lt_of_not_ge hhi)⟩

end TwinJacobsthal.Pass200
