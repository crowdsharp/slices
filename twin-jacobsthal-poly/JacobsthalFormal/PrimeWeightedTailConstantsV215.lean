import JacobsthalFormal.PrimeWeightedRealV215
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal
noncomputable section

theorem primePowerUpperPrimes_complete :
    (Finset.range 48).filter Nat.Prime = primePowerUpperPrimes := by decide +kernel

theorem primePowerCorrection47_upper : primePowerCorrection 47 ≤ (737/1000:ℝ) := by
  have hsum : primePowerCorrection 47 ≤
      ∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1)) := by
    unfold primePowerCorrection
    norm_num only [show 47+1=48 from rfl]
    rw [primePowerUpperPrimes_complete]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast (primePowerUpperPrimes_valid p hp).1.one_lt.le
    exact div_le_div_of_nonneg_right (primePowerLogUpper_ge hp)
      (mul_nonneg (by linarith) (by linarith))
  have hq : (∑ p ∈ primePowerUpperPrimes,
      (primePowerLogLower p+1/1000000)/((p:ℚ)*((p:ℚ)-1))) ≤ (737/1000:ℚ) := by decide +kernel
  have hr : (∑ p ∈ primePowerUpperPrimes,
      ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ (737/1000:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] using hh
  exact hsum.trans hr

theorem primePowerTailPotential47_upper : primePowerTailPotential 47 ≤ (5158888/47000000:ℝ) := by
  have h64 : Real.log 64 = 6*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 6
    norm_num at h
    exact h
  have h48 : Real.log 48 ≤ Real.log 64 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 := primePowerUpperLog2_bounds.2
  rw [h64] at h48
  unfold primePowerTailPotential
  norm_num
  linarith

/-- A simple numeric width; the tunable formula remains available and can be sharper. -/
theorem primeLogTailWidth47_upper : primeLogTailWidth 47 ≤ (151/100:ℝ) := by
  have hQ := primePowerCorrection47_upper
  have hF := primePowerTailPotential47_upper
  unfold primeLogTailWidth
  linarith
end
end JacobsthalFormal
