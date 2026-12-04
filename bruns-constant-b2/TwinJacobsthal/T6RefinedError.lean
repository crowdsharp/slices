import TwinJacobsthal.T6ConstantNumerics

open MeasureTheory Set
namespace TwinJacobsthal
noncomputable section

theorem D6ErrorDensity_refined_bound {x : ℝ} (hx : 1≤x) :
    |D6ErrorDensity x|≤(32/9)*x^(-(3/2:ℝ))+(4/3)*x^(-2:ℝ) := by
  have hx0 : 0<x := by linarith
  rw [D6ErrorDensity,abs_div,abs_of_pos (sq_pos_of_pos hx0)]
  calc
    _ ≤ ((32/9)*Real.sqrt x+4/3)/x^2 :=
      div_le_div_of_nonneg_right (D6_log_error hx) (sq_nonneg x)
    _ = _ := by
      rw [add_div, mul_div_assoc, sqrt_div_square_eq_rpow hx0,
        show (-2:ℝ)=-(2:ℝ) by norm_num, Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
      ring

theorem D6ErrorDensity_refined_tail {x : ℝ} (hx : 1≤x) :
    |∫ t in Ioi x,D6ErrorDensity t|≤(64/9)/Real.sqrt x+(4/3)/x := by
  have hx0 : 0<x := by linarith
  have hi := ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1)
    hx0).const_mul (32/9:ℝ)).add
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hx0).const_mul (4/3:ℝ))
  have h := norm_integral_le_of_norm_le hi (show ∀ᵐ t ∂volume.restrict (Ioi x),
      ‖D6ErrorDensity t‖≤(32/9)*t^(-(3/2:ℝ))+(4/3)*t^(-2:ℝ) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using D6ErrorDensity_refined_bound (hx.trans ht.le))
  simp only [Pi.add_apply] at h
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_inverse_sqrt_cube hx0, integral_Ioi_rpow_of_lt (by norm_num) hx0] at h
  · norm_num [Real.rpow_neg_one] at h
    simpa only [Real.norm_eq_abs] using h.trans_eq (by ring)
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul _
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul _

/-- A sharper complete tail estimate, valid at every real cutoff. -/
theorem T6_log_error_refined {x : ℝ} (hx : 1≤x) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤(32/3)/Real.sqrt x+(8/3)/x := by
  have hx0 : 0<x := by linarith
  have he : |D6Remainder x/x|≤(32/9)/Real.sqrt x+(4/3)/x := by
    rw [abs_div,abs_of_pos hx0]
    calc
      _ ≤ ((32/9)*Real.sqrt x+4/3)/x :=
        div_le_div_of_nonneg_right (D6_log_error hx) hx0.le
      _ = _ := by rw [add_div,mul_div_assoc,Real.sqrt_div_self']; ring
  rw [T6_remainder_identity hx]
  calc
    _ ≤ |D6Remainder x/x|+|∫ t in Ioi x,D6ErrorDensity t| := abs_sub _ _
    _ ≤ _ := add_le_add he (D6ErrorDensity_refined_tail hx)
    _ = _ := by ring

/-- The analytic tail alone suffices beyond 1024. -/
theorem T6_log_error_large_two {x : ℝ} (hx : 1024≤x) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤2*x^(-(1/4:ℝ)) := by
  have hx0 : 0<x := by linarith
  let q := x^(1/4:ℝ)
  have hq0 : 0<q := Real.rpow_pos_of_pos hx0 _
  have hq4 : q^4=x := by dsimp [q]; rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hq : (11/2:ℝ)≤q := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hq0.le
    rw [hq4]; norm_num; linarith
  have hs : Real.sqrt x=q^2 := by
    apply (Real.sqrt_eq_iff_eq_sq hx0.le (sq_nonneg q)).mpr
    nlinarith [hq4]
  have ht : (32/3)/Real.sqrt x+(8/3)/x≤2*x^(-(1/4:ℝ)) := by
    rw [hs,Real.rpow_neg hx0.le]
    change (32/3)/q^2+(8/3)/x≤2*q⁻¹
    rw [← hq4]
    have he : (32/3)/q^2+(8/3)/q^4=((32/3)*q^2+8/3)/q^4 := by field_simp; ring
    rw [he]
    apply (div_le_div_iff₀ (pow_pos hq0 4) hq0).mpr
    have hq2 : (121/4:ℝ)≤q^2 := by nlinarith
    have hm := mul_nonneg (show 0≤2*q-32/3 by linarith) (show 0≤q^2-8 by linarith)
    have hm2 := mul_nonneg (show 0≤q by positivity) hm
    nlinarith
  exact (T6_log_error_refined (by linarith)).trans ht

end
end TwinJacobsthal
