import TwinJacobsthal.WeightedCubicKernel
import TwinJacobsthal.ContourKernelCoefficientBounds

namespace TwinJacobsthal
noncomputable section

theorem qContourCorrection_weighted_local_bound {p : ℕ} (hp : p.Prime) :
    kernelAbsWeight qContourCorrection (-(3/4)) p+
      kernelAbsWeight qContourCorrection (-(3/4)) (p^2)+
      kernelAbsWeight qContourCorrection (-(3/4)) (p^3) ≤
        21*(p:ℝ)^(-(3/2:ℝ)) := by
  by_cases h5 : 5≤p
  · have h1 := kernelAbsWeight_prime_power_le_pseries qContourCorrection
      (p:=p) (k:=1) (m:=1) (s:=-(3/4)) (A:=10) (by omega) (by norm_num)
      (by norm_num) (by simpa using qContourCorrection_prime_abs_bound hp h5)
    have h2 := kernelAbsWeight_prime_power_le_pseries qContourCorrection
      (p:=p) (k:=2) (m:=0) (s:=-(3/4)) (A:=7) (by omega) (by norm_num)
      (by norm_num) (by simpa using qContourCorrection_square_abs_bound hp h5)
    have h3 := kernelAbsWeight_prime_power_le_pseries qContourCorrection
      (p:=p) (k:=3) (m:=0) (s:=-(3/4)) (A:=4) (by omega) (by norm_num)
      (by norm_num) (by simpa using qContourCorrection_cube_abs_bound hp h5)
    simp only [pow_one] at h1
    linarith
  · have hs := prime_lt_five_cases hp h5
    have h1 := qContourCorrection_small_prime_pow (k:=1) hs (by decide)
    have h2 := qContourCorrection_small_prime_pow (k:=2) hs (by decide)
    have h3 := qContourCorrection_small_prime_pow (k:=3) hs (by decide)
    simp only [pow_one] at h1
    simp only [kernelAbsWeight, h1, h2, h3, abs_zero, zero_mul, add_zero]
    positivity

theorem gContourCorrection_weighted_local_bound {p : ℕ} (hp : p.Prime) :
    kernelAbsWeight gContourCorrection (1/4) p+
      kernelAbsWeight gContourCorrection (1/4) (p^2)+
      kernelAbsWeight gContourCorrection (1/4) (p^3) ≤
        17*(p:ℝ)^(-(3/2:ℝ)) := by
  by_cases h5 : 5≤p
  · have h1 := kernelAbsWeight_prime_power_le_pseries gContourCorrection
      (p:=p) (k:=1) (m:=2) (s:=1/4) (A:=7) (by omega) (by norm_num)
      (by norm_num) (by simpa using gContourCorrection_prime_abs_bound hp h5)
    have h2 := kernelAbsWeight_prime_power_le_pseries gContourCorrection
      (p:=p) (k:=2) (m:=2) (s:=1/4) (A:=6) (by omega) (by norm_num)
      (by norm_num) (by simpa using gContourCorrection_square_abs_bound hp h5)
    have h3 := kernelAbsWeight_prime_power_le_pseries gContourCorrection
      (p:=p) (k:=3) (m:=3) (s:=1/4) (A:=4) (by omega) (by norm_num)
      (by norm_num) (by simpa using gContourCorrection_cube_abs_bound hp h5)
    simp only [pow_one] at h1
    linarith
  · have hs := prime_lt_five_cases hp h5
    have h1 := gContourCorrection_small_prime_pow (k:=1) hs (by decide)
    have h2 := gContourCorrection_small_prime_pow (k:=2) hs (by decide)
    have h3 := gContourCorrection_small_prime_pow (k:=3) hs (by decide)
    simp only [pow_one] at h1
    simp only [kernelAbsWeight, h1, h2, h3, abs_zero, zero_mul, add_zero]
    positivity

/-- The Q kernel converges absolutely with the stronger three-quarter divisor weight. -/
theorem qContourCorrection_weighted_summable :
    Summable (kernelAbsWeight qContourCorrection (-(3/4))) := by
  exact kernelAbsWeight_summable _ _ 21 (by norm_num) (by simp)
    qContourCorrection_one qContourCorrection_multiplicative.map_mul_of_coprime
    (fun _ hp k => qContourCorrection_prime_pow_ge_four hp k)
    (fun _ hp => qContourCorrection_weighted_local_bound hp)

/-- The G kernel converges absolutely even after multiplying by the quarter power. -/
theorem gContourCorrection_weighted_summable :
    Summable (kernelAbsWeight gContourCorrection (1/4)) := by
  exact kernelAbsWeight_summable _ _ 17 (by norm_num) (by simp)
    gContourCorrection_one gContourCorrection_multiplicative.map_mul_of_coprime
    (fun _ hp k => gContourCorrection_prime_pow_ge_four hp k)
    (fun _ hp => gContourCorrection_weighted_local_bound hp)

end
end TwinJacobsthal
