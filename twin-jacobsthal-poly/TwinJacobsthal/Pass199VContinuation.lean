import TwinJacobsthal.Pass199VFinite
import TwinJacobsthal.Pass121VTail

namespace TwinJacobsthal.Pass199
noncomputable section

private theorem log20m_lower : (1681/100:ℝ) ≤ Real.log 20000000 := by
  have h := Subcubic.Pass122.ledger20000000.coarse.llo
  norm_num [Subcubic.Pass110.val, Subcubic.Pass110.precision] at h
  exact le_trans (by norm_num) h

/-- The strict product decreases beyond the ledger while the logarithm
increases by at most 7/100 up through 21,400,000. -/
theorem v_upper_20000000_to_21400000 {z : ℝ} (hz : 20000000 ≤ z) (hZ : z ≤ 21400000) :
    sieveV z*(Real.log z)^2 ≤ 2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hratio : z/(20000000:ℝ) ≤ 107/100 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<20000000)).mpr
    linarith only [hZ]
  have hLog := Real.log_le_sub_one_of_pos
    (div_pos (by linarith only [hz]) (by norm_num : (0:ℝ)<20000000))
  rw [Real.log_div (by linarith only [hz]) (by norm_num)] at hLog
  have h₁ : Real.log z ≤ (1688/1681)*Real.log 20000000 := by
    linarith only [hratio,hLog,log20m_lower]
  have h₀ : 0 ≤ Real.log z := Real.log_nonneg (by linarith only [hz])
  have hU : sieveV z*(Real.log z)^2 ≤ (2518824:ℝ)/1000000 := calc
    _ ≤ sieveV 20000000*((1688/1681)*Real.log 20000000)^2 :=
      mul_le_mul (sieveV_antitone hz) (pow_le_pow_left₀ h₀ h₁ 2)
        (sq_nonneg _) (sieveV_pos _).le
    _ = (1688/1681:ℝ)^2*(sieveV 20000000*(Real.log 20000000)^2) := by ring
    _ ≤ (1688/1681:ℝ)^2*(249752/100000) :=
      mul_le_mul_of_nonneg_left (v_upper_200000_to_20000000 (by norm_num) le_rfl).1 (sq_nonneg _)
    _ ≤ _ := by norm_num
  exact ⟨hU, (mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans hU⟩

/-- The manuscript's density band through 21,400,000 and on the
unconditional analytic tail beginning at exp(155.1)+1. -/
theorem v_band_finite_or_tail {z : ℝ} (hz : 19 ≤ z)
    (h : z ≤ 21400000 ∨ Real.exp (1551/10)+1 ≤ z) : Pass96.VBand z := by
  rcases h with h | h
  · by_cases hZ : z ≤ 20000000
    · exact v_band_19_to_20000000 hz hZ
    · exact ⟨(Pass100.lower_both_global hz).2,
        (v_upper_20000000_to_21400000 (le_of_not_ge hZ) h).1⟩
  · exact ⟨(Pass100.lower_both_global hz).2, (Pass121.upper_both_after_exp1551 h).1⟩

end
end TwinJacobsthal.Pass199
