import TwinJacobsthal.Pass111Ratio
import TwinJacobsthal.Pass111Density

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open TwinJacobsthal.Pass110
open Goldbach.ArithmeticSupports
noncomputable section

/-- The complete finite remainder is bounded without unproved numerical
estimates for any divisor sum. -/
theorem upperRemainder_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x z : ℝ} (hx : 1 < x) (hz : ∀ p ∈ Q, (p:ℝ) < z) :
    (upperRemainder Q x:ℝ) ≤
      (z-2)*x^2*(1/Goldbach.LogDP.sieveDensity Q-1) := by
  have hb (p : ℕ) (hp : p ∈ Q) :
      2*((selbergQ6 (before Q p) x:ℝ)/(selbergG2 (before Q p) x:ℝ))^2 ≤
        (z-2)*x^2*((2/((p:ℝ)-2))/Goldbach.LogDP.sieveDensity (before Q p)) := by
    have hpre : ∀ r ∈ before Q p, 5 ≤ r := fun r hr => hQ r (Finset.mem_filter.mp hr).1
    have hD := Goldbach.LogDP.sieveDensity_pos (fun r hr => by have := hpre r hr; omega)
    have hr := (le_div_iff₀ hD).mpr (selberg_ratio_squared_density hpre hx)
    have hfirst : 2*((selbergQ6 (before Q p) x:ℝ)/(selbergG2 (before Q p) x:ℝ))^2 ≤
        2*x^2/Goldbach.LogDP.sieveDensity (before Q p) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)
    have hpR : (5:ℝ) ≤ p := by exact_mod_cast hQ p hp
    have hp2 : (0:ℝ) < (p:ℝ)-2 := by linarith
    have he : 2*x^2/Goldbach.LogDP.sieveDensity (before Q p) =
        ((p:ℝ)-2)*x^2*((2/((p:ℝ)-2))/Goldbach.LogDP.sieveDensity (before Q p)) := by
      field_simp [hp2.ne',hD.ne']
      ring
    apply hfirst.trans
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hz p hp]) (sq_nonneg x))
      (div_nonneg (div_nonneg (by norm_num) hp2.le) hD.le)
  calc
    (upperRemainder Q x:ℝ) = ∑ p ∈ Q,
        2*((selbergQ6 (before Q p) x:ℝ)/(selbergG2 (before Q p) x:ℝ))^2 := by
      simp only [upperRemainder,Rat.cast_sum,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div]
    _ ≤ ∑ p ∈ Q, (z-2)*x^2*((2/((p:ℝ)-2))/Goldbach.LogDP.sieveDensity (before Q p)) :=
      Finset.sum_le_sum hb
    _ = _ := by rw [← Finset.mul_sum,inverse_density_sum Q hQ]

theorem top_remainder_bound {z : ℝ} (hz : 19 ≤ z) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      (z-2)*(z^11+1)^2*(1/sieveV z-1) := by
  have hx : 1 < z^11+1 := by
    have hpow : 0 < z^11 := pow_pos (by linarith) _
    linarith only [hpow]
  have h := upperRemainder_bound (roughPrimes ⌈z⌉₊)
    (fun p hp => (mem_roughPrimes.mp hp).2.1) hx
    (fun p hp => Nat.lt_ceil.mp (mem_roughPrimes.mp hp).1)
  simpa only [density_at_ceil] using h

end
end TwinJacobsthal.Pass111
