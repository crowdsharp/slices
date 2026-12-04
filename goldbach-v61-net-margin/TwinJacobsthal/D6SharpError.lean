import TwinJacobsthal.D6SmallErrorCertificate

namespace TwinJacobsthal
noncomputable section

theorem D6_log_error_small {x : ℝ} (hx : 1≤x) (hx81 : x<81) :
    |D6 x-D6LogMain x|≤(5/4)*Real.sqrt x := by
  let n : ℕ := ⌊x⌋₊
  have hn : 1≤n := (Nat.le_floor_iff (show 0≤x by linarith)).mpr (by simpa using hx)
  have hnx : (n:ℝ)≤x := Nat.floor_le (by linarith)
  have hxn : x<(n:ℝ)+1 := Nat.lt_floor_add_one x
  have hn81 : n<81 := by
    have h : (n:ℝ)<81 := hnx.trans_lt hx81
    exact_mod_cast h
  exact D6ErrorCell_sound
    (d6SmallError_certificate n (Finset.mem_range.mpr hn81) hn) hnx hxn.le

theorem D6_log_error_large {x : ℝ} (hx : 81≤x) :
    |D6 x-D6LogMain x|≤(5/4)*x^(3/4:ℝ) := by
  have hx0 : 0<x := by linarith
  have hs : 9≤Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; exact hx)
  have hq : (3:ℝ)≤x^(1/4:ℝ) := by
    have he : (81:ℝ)^(1/4:ℝ)=3 := by
      rw [show (81:ℝ)=3^4 by norm_num]
      simpa using Real.pow_rpow_inv_natCast (show (0:ℝ)≤3 by norm_num) (by decide : (4:ℕ)≠0)
    rw [← he]
    exact Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have he : x^(3/4:ℝ)=Real.sqrt x*x^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  rw [he]
  have h := D6_log_error (show 1≤x by linarith)
  have hm := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg x)
  nlinarith

/-- A uniform three-quarter-power bound, sharper than the manuscript's core constant. -/
theorem D6_log_error_five_fourths {x : ℝ} (hx : 1≤x) :
    |D6 x-D6LogMain x|≤(5/4)*x^(3/4:ℝ) := by
  by_cases h : x<81
  · apply (D6_log_error_small hx h).trans
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ)≤3/4)) (by norm_num)
  · exact D6_log_error_large (le_of_not_gt h)

/-- The same bound covers the otherwise omitted interval below one. -/
theorem D6_log_error_positive {x : ℝ} (hx : 0<x) :
    |D6 x-D6LogMain x|≤(5/4)*x^(3/4:ℝ) := by
  by_cases h1 : 1≤x
  · exact D6_log_error_five_fourths h1
  have hx1 : x≤1 := (lt_of_not_ge h1).le
  have hD : D6 x=0 := contourSum_eq_zero_of_le_one _ hx1
  have hu : 1≤x⁻¹ := (one_le_inv₀ hx).mpr hx1
  have hlog := abs_log_le_four_quarter_power hu
  rw [Real.log_inv, abs_neg, Real.inv_rpow hx.le] at hlog
  have hp : x≤x^(3/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (3/4:ℝ)≤1)
  have he : x*(x^(1/4:ℝ))⁻¹=x^(3/4:ℝ) := by
    rw [← Real.rpow_neg hx.le]
    calc
      _ = x^(1:ℝ)*x^(-(1/4:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  rw [hD, zero_sub, abs_neg, D6LogMain]
  calc
    _ ≤ |x*Real.log x/9|+|(2*sixWheelEulerConstant/3-1/9)*x| := abs_add _ _
    _ = x*|Real.log x|/9+(2*sixWheelEulerConstant/3-1/9)*x := by
      rw [abs_div, abs_mul, abs_of_pos hx, abs_of_pos (by norm_num : (0:ℝ)<9),
        abs_mul, abs_of_pos D6_linear_coefficient_pos, abs_of_pos hx]
    _ ≤ (4/9)*x^(3/4:ℝ)+(294/1000)*x^(3/4:ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog hx.le
      have hc := mul_le_mul_of_nonneg_right D6_linear_coefficient_coarse_bounds.2 hx.le
      have ht := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤294/1000)
      rw [show x*(4*(x^(1/4:ℝ))⁻¹)=4*(x*(x^(1/4:ℝ))⁻¹) by ring, he] at hm
      linarith
    _ ≤ _ := by have := Real.rpow_nonneg hx.le (3/4:ℝ); nlinarith

end
end TwinJacobsthal
