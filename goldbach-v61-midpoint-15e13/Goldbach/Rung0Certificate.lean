import Goldbach.Rung0Trace
import Goldbach.GridDensityTicks
import Goldbach.InPlaceWeightBounds

/-! The first-rung numerical states certify arithmetic sums and normalized
denominators. The full-product shortcut removes the log-grid loss at W=35. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open FixedPoint Logarithm InPlaceDP LogDP ArithmeticSupports

theorem J_lower35 : (2066666666666666/1000000000000000 : ℝ) ≤ J primes.toFinset 35 := by
  have h := (integer_arrays scale (by norm_num [scale]) primes primes_nodup primes_valid
    (by decide : 1 ≤ (35 : ℕ)) (by decide : (35 : ℕ) ≤ 196)).1
  rw [capacity_eq] at h
  change (prefixSum (LogGridDP.lowerArray scale capacity primes) (sourceLowerCut capacity 35) : ℝ)/(scale : ℝ) ≤ _ at h
  rw [extraction_indices.1,lower_prefix35] at h
  norm_num [scale] at h ⊢
  exact h

theorem J_lower36 : (2333333333333332/1000000000000000 : ℝ) ≤ J primes.toFinset 36 := by
  have h := (integer_arrays scale (by norm_num [scale]) primes primes_nodup primes_valid
    (by decide : 1 ≤ (36 : ℕ)) (by decide : (36 : ℕ) ≤ 196)).1
  rw [capacity_eq] at h
  change (prefixSum (LogGridDP.lowerArray scale capacity primes) (sourceLowerCut capacity 36) : ℝ)/(scale : ℝ) ≤ _ at h
  rw [extraction_indices.2.2.1,lower_prefix36] at h
  norm_num [scale] at h ⊢
  exact h

theorem Q_upper35 : Q primes.toFinset 35 ≤ 21 := by
  have h := (integer_arrays scale (by norm_num [scale]) primes primes_nodup primes_valid
    (by decide : 1 ≤ (35 : ℕ)) (by decide : (35 : ℕ) ≤ 196)).2
  rw [capacity_eq] at h
  change _ ≤ (prefixSum (LogGridDP.upperArray scale capacity primes) (sourceUpperCut capacity 35) : ℝ)/(scale : ℝ) at h
  rw [extraction_indices.2.1,upper_prefix35] at h
  norm_num [scale] at h
  exact h

theorem density_ticks : densityLoop scale primes = 428571428571428 := by decide +kernel

theorem normalized_lower36 : (999999999999998/1000000000000000 : ℝ) ≤ normalizedJ primes.toFinset 36 := by
  have hV := densityLoop_certificate scale (by norm_num [scale]) primes primes_nodup
    (fun p hp => (primes_valid p hp).2)
  have h := normalized_ticks scale (densityLoop scale primes) 2333333333333332
    (by norm_num [scale]) (by norm_num) (by simpa using primes_valid) hV.2
    (by simpa only [scale,Int.cast_ofNat] using J_lower36)
  rw [density_ticks] at h
  norm_num [scale] at h ⊢
  exact h

theorem full_product : primeProduct primes.toFinset = 35 := by norm_num [primes,primeProduct]

theorem normalized_full {W : ℝ} (hW : 35 ≤ W) : normalizedJ primes.toFinset W = 1 := by
  apply normalized_full_product (by simpa using primes_valid)
  rw [full_product]
  simpa using hW

theorem normalized_rounding_gap35 :
    densityLoop scale primes*2066666666666666/scale = 885714285714284 ∧ normalizedJ primes.toFinset 35 = 1 := by
  constructor
  · rw [density_ticks]
    decide +kernel
  · exact normalized_full le_rfl

end Rung0
end LogGridDP
end Goldbach
