import TwinJacobsthal.GSecondLogCertificate15

namespace TwinJacobsthal
noncomputable section

theorem gPrimeSecondLogPartial_4096_enclosure :
    (4219445742153/1000000000000:ℝ)≤gPrimeSecondLogPartial 4096 ∧
      gPrimeSecondLogPartial 4096≤(4219445869319/1000000000000:ℝ) := by
  have h := rationalSumBracket_divide gPrimeSecondLogTerm gSecondLogBracket_4096
  simpa only [gPrimeSecondLogPartial,Prod.fst,Prod.snd,Int.cast_ofNat] using h

theorem gPrimeSecondLogTail_4096_upper :
    gPrimeSecondLogTail 4096≤(1716/10000:ℝ) := by
  have hl : Real.log (4096:ℝ)=12*Real.log 2 := by
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow]
    norm_num
  have h0 : 0≤Real.log (4096:ℝ) := Real.log_nonneg (by norm_num)
  have hu : Real.log (4096:ℝ)≤(83178/10000:ℝ) := by
    rw [hl]
    linarith [Real.log_two_lt_d9]
  have hs := pow_le_pow_left₀ h0 hu 2
  unfold gPrimeSecondLogTail
  norm_num
  nlinarith

/-- A finite certificate and the all-integer tail enclose the complete prime sum. -/
theorem gPrimeSecondLogSum_enclosure :
    (42194/10000:ℝ)≤gPrimeSecondLogSum ∧ gPrimeSecondLogSum≤(43911/10000:ℝ) := by
  have h := gPrimeSecondLogSum_partial_bounds (N:=4096) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hp := gPrimeSecondLogPartial_4096_enclosure
  constructor <;> linarith [gPrimeSecondLogTail_4096_upper]

end
end TwinJacobsthal
