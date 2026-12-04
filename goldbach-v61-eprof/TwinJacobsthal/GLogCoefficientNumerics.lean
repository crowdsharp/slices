import TwinJacobsthal.GPrimeLogCertificate127
import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.TwinConstantNumerics

namespace TwinJacobsthal
noncomputable section

theorem gPrimeLogPartial_32768_enclosure :
    (451320951267/1000000000000:ℝ)≤gPrimeLogPartial 32768 ∧
      gPrimeLogPartial 32768≤(451320989173/1000000000000:ℝ) := by
  have h := gPrimeLogBracket_32768
  norm_num only [GPrimeLogBracket, Prod.fst, Prod.snd, Int.cast_ofNat] at h
  constructor <;> linarith

theorem gPrimeLogTail_32768_upper : gPrimeLogTail 32768≤(69568/100000000:ℝ) := by
  have hl : Real.log (32768:ℝ)=15*Real.log 2 := by
    rw [show (32768:ℝ)=2^15 by norm_num, Real.log_pow]
    norm_num
  unfold gPrimeLogTail
  rw [hl]
  norm_num
  linarith [Real.log_two_lt_d9]

/-- Includes every prime beyond the cutoff through the analytic telescoping tail. -/
theorem gPrimeLogSum_enclosure :
    (45132095/100000000:ℝ)≤gPrimeLogSum ∧
      gPrimeLogSum≤(45201667/100000000:ℝ) := by
  have h := gPrimeLogSum_partial_bounds (N:=32768) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hp := gPrimeLogPartial_32768_enclosure
  constructor <;> linarith [gPrimeLogTail_32768_upper]

/-- Strengthened enclosure of the actual logarithmic coefficient in G2. -/
theorem gContourLogCoefficient_enclosure :
    (51636958/100000000:ℝ)≤gContourLogCoefficient ∧
      gContourLogCoefficient≤(51647055/100000000:ℝ) := by
  rw [gContourLogCoefficient_prime_sum]
  have hγ := sixWheelEulerConstant_enclosure_pass34
  have hs := gPrimeLogSum_enclosure
  constructor
  · calc
      _ ≤ (6311570/100000000:ℝ)*(12*(60655630/100000000)+2*(45132095/100000000)) := by norm_num
      _ ≤ gContourLeadingCoefficient*(12*(60655630/100000000)+2*(45132095/100000000)) :=
        mul_le_mul_of_nonneg_right gContourLeadingCoefficient_enclosure.1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) gContourLeadingCoefficient_pos.le
  · calc
      _ ≤ gContourLeadingCoefficient*(12*(60655647/100000000)+2*(45201667/100000000)) :=
        mul_le_mul_of_nonneg_left (by linarith) gContourLeadingCoefficient_pos.le
      _ ≤ (6311729/100000000:ℝ)*(12*(60655647/100000000)+2*(45201667/100000000)) :=
        mul_le_mul_of_nonneg_right gContourLeadingCoefficient_enclosure.2 (by norm_num)
      _ ≤ _ := by norm_num

/-- The B2 interval of Lemma 3.2(2), with no unproved numerical hypotheses. -/
theorem gContourLogCoefficient_paper_enclosure :
    (51636850/100000000:ℝ)≤gContourLogCoefficient ∧
      gContourLogCoefficient≤(51648088/100000000:ℝ) := by
  have h := gContourLogCoefficient_enclosure
  constructor <;> linarith

end
end TwinJacobsthal
