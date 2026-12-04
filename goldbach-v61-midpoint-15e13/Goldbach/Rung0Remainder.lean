import Goldbach.GridDensityUpper
import Goldbach.GridHybridRemainder
import Goldbach.Rung0Certificate
import Goldbach.Rung0Buchstab

/-! Exact upward ticks and first-rung full-product error choices.
The bound 8 is a core Buchstab error, not the full Richert-deletion budget. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open FixedPoint LogDP ArithmeticSupports SelbergCounting

def rmaxTicks : ℤ := ceilDiv (ceilDiv (scale*4) 3*6) 5

theorem density_upper_ticks : densityUpperLoop scale primes = 428571428571429 := by decide +kernel

theorem density_enclosure : Contains scale ⟨428571428571428,428571428571429⟩
    (sieveDensity primes.toFinset) := by
  have h := density_interval scale primes primes_nodup (fun p hp => (primes_valid p hp).2)
  rwa [density_ticks,density_upper_ticks] at h

theorem rmax_ticks : rmaxTicks = 1600000000000001 := by decide +kernel

theorem local_loss_upper (M : ℕ) : goldbachJLoss M primes.toFinset ≤ (rmaxTicks : ℝ)/(scale : ℝ) := by
  rw [rmax_ticks]
  norm_num [primes,goldbachJLoss,goldbachJLossFactor,scale]
  split_ifs <;> norm_num

theorem quotient_ticks : quotientUpper scale scale scale = scale ∧
    quotientUpper scale (5*scale) scale = 5*scale ∧ inverseGapUpper scale scale = 0 := by decide +kernel

theorem remainder_ticks :
    (remainderCode scale scale rmaxTicks (quotientUpper scale scale scale)).hi = 3200000000000002 ∧
    (remainderCode scale 600000000000000 rmaxTicks (quotientUpper scale (5*scale) scale)).hi = 28800000000000025 := by
  rw [rmax_ticks,quotient_ticks.1,quotient_ticks.2.1]
  decide +kernel

theorem selected_error_ticks :
    min (2*scale) (remainderCode scale scale rmaxTicks (quotientUpper scale scale scale)).hi+
    min (6*scale) (remainderCode scale 600000000000000 rmaxTicks (quotientUpper scale (5*scale) scale)).hi = 8*scale := by
  rw [remainder_ticks.1,remainder_ticks.2]
  decide +kernel

theorem linear_error_formula (M : ℕ) : linearBuchstabError M primes.toFinset =
    (nu M 5 : ℝ)+(nu M 7 : ℝ)*(1+(nu M 5 : ℝ)) := by
  norm_num [linearBuchstabError,primes,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton]

theorem linear_error_le_eight (M : ℕ) : linearBuchstabError M primes.toFinset ≤ 8 := by
  rw [linear_error_formula]
  have h5 : (nu M 5 : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M 5).2
  have h7 : (nu M 7 : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M 7).2
  have h5n : (0 : ℝ) ≤ nu M 5 := Nat.cast_nonneg _
  have h7n : (0 : ℝ) ≤ nu M 7 := Nat.cast_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h7)]

theorem density_lower_all_M (M : ℕ) :
    (428571428571428/1000000000000000 : ℝ) ≤ goldbachDensity M primes.toFinset := by
  have h := (contains_bounds (by norm_num [scale] : 0 < scale) density_enclosure).1
  exact h.trans (sieveDensity_le_goldbachDensity M (by simpa using (fun p hp => (primes_valid p hp).2)))

end Rung0
end LogGridDP
end Goldbach
