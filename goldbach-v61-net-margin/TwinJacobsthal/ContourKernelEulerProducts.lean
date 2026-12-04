import TwinJacobsthal.ContourKernelTails
import TwinJacobsthal.ContourFreeLocalFactors

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def qContourNormalized (n : ℕ) : ℝ := qContourCorrection n/(n:ℝ)

theorem qContourNormalized_zero : qContourNormalized 0=0 := by simp [qContourNormalized]
theorem qContourNormalized_one : qContourNormalized 1=1 := by
  simp [qContourNormalized, qContourCorrection_one]

theorem qContourNormalized_mul {m n : ℕ} (h : m.Coprime n) :
    qContourNormalized (m*n)=qContourNormalized m*qContourNormalized n := by
  simp only [qContourNormalized, qContourCorrection_multiplicative.map_mul_of_coprime h,
    Nat.cast_mul, mul_div_mul_comm]

theorem qContourNormalized_norm_summable : Summable (fun n => ‖qContourNormalized n‖) := by
  simpa only [qContourNormalized, Real.norm_eq_abs, abs_div,
    Nat.abs_cast] using qContourCorrection_normalized_abs_summable

theorem gContourCorrection_norm_summable : Summable (fun n => ‖gContourCorrection n‖) := by
  simpa only [Real.norm_eq_abs] using gContourCorrection_abs_summable

theorem qContourNormalized_summable : Summable qContourNormalized :=
  qContourNormalized_norm_summable.of_norm

theorem gContourCorrection_summable : Summable (fun n => gContourCorrection n) :=
  gContourCorrection_norm_summable.of_norm

theorem qContourNormalized_prime_power_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, qContourNormalized (p^k)) =
      if 5≤p then qContourKernel (p:ℝ) (1/(p:ℝ)) else 1 := by
  rw [(cubic_prime_power_hasSum qContourNormalized p qContourNormalized_one
    (fun k => by simp [qContourNormalized, qContourCorrection_prime_pow_ge_four hp k])).tsum_eq]
  by_cases h5 : 5≤p
  · rw [if_pos h5]
    simp only [qContourNormalized, qContourCorrection_prime hp h5,
      qContourCorrection_prime_square hp h5, qContourCorrection_prime_cube hp h5,
      Nat.cast_pow, qContourKernel]
    ring
  · rw [if_neg h5]
    have hs := prime_lt_five_cases hp h5
    have h1 := qContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    simp [qContourNormalized, h1, qContourCorrection_small_prime_pow (k:=2) hs (by decide),
      qContourCorrection_small_prime_pow (k:=3) hs (by decide)]

theorem gContourCorrection_prime_power_sum {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, gContourCorrection (p^k)) =
      if 5≤p then gContourKernel (p:ℝ) 1 else 1 := by
  rw [(cubic_prime_power_hasSum gContourCorrection p gContourCorrection_one
    (fun k => gContourCorrection_prime_pow_ge_four hp k)).tsum_eq]
  by_cases h5 : 5≤p
  · rw [if_pos h5]
    simp only [gContourCorrection_prime hp h5, gContourCorrection_prime_square hp h5,
      gContourCorrection_prime_cube hp h5, gContourKernel]
    ring
  · rw [if_neg h5]
    have hs := prime_lt_five_cases hp h5
    have h1 := gContourCorrection_small_prime_pow (k:=1) hs (by decide)
    simp only [pow_one] at h1
    simp [h1, gContourCorrection_small_prime_pow (k:=2) hs (by decide),
      gContourCorrection_small_prime_pow (k:=3) hs (by decide)]

theorem qContourNormalized_eulerProduct_hasProd :
    HasProd (fun p : Nat.Primes =>
      if 5≤(p:ℕ) then qContourKernel (p:ℝ) (1/(p:ℝ)) else 1)
      (∑' n : ℕ, qContourNormalized n) := by
  have h := EulerProduct.eulerProduct_hasProd qContourNormalized_one
      (fun h => qContourNormalized_mul h) qContourNormalized_norm_summable
      qContourNormalized_zero
  convert h using 1
  funext p
  exact (qContourNormalized_prime_power_sum p.property).symm

theorem gContourCorrection_eulerProduct_hasProd :
    HasProd (fun p : Nat.Primes =>
      if 5≤(p:ℕ) then gContourKernel (p:ℝ) 1 else 1)
      (∑' n : ℕ, gContourCorrection n) := by
  have h := EulerProduct.eulerProduct_hasProd gContourCorrection_one
      (fun h => gContourCorrection_multiplicative.map_mul_of_coprime h)
      gContourCorrection_norm_summable (by simp)
  convert h using 1
  funext p
  exact (gContourCorrection_prime_power_sum p.property).symm

/-- The rational Euler factors appearing in the paper are now convergent products. -/
theorem qContourNormalized_rational_eulerProduct :
    HasProd (fun p : Nat.Primes => if 5≤(p:ℕ) then
      ((p:ℝ)-1)^2*((p:ℝ)^2+2)/((p:ℝ)^3*((p:ℝ)-2)) else 1)
      (∑' n : ℕ, qContourNormalized n) := by
  convert qContourNormalized_eulerProduct_hasProd using 1
  funext p
  split_ifs with h5
  · exact (qContourKernel_at_inverse (by exact_mod_cast p.property.ne_zero)
      (by
        have h : (5:ℝ)≤p := by exact_mod_cast h5
        linarith)).symm
  · rfl

theorem gContourCorrection_rational_eulerProduct :
    HasProd (fun p : Nat.Primes => if 5≤(p:ℕ) then
      ((p:ℝ)-1)^2/((p:ℝ)*((p:ℝ)-2)) else 1)
      (∑' n : ℕ, gContourCorrection n) := by
  convert gContourCorrection_eulerProduct_hasProd using 1
  funext p
  split_ifs with h5
  · exact (gContourKernel_at_one (by exact_mod_cast p.property.ne_zero)
      (by
        have h : (5:ℝ)≤p := by exact_mod_cast h5
        linarith)).symm
  · rfl

end
end TwinJacobsthal
