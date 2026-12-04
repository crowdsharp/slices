import TwinJacobsthal.SixWheelReciprocalAsymptotic

open Filter Topology Asymptotics MeasureTheory Set
namespace TwinJacobsthal
noncomputable section

theorem D6ErrorDensity_tail_tendsto :
    Tendsto (fun x : ℝ => ∫ t in Ioi x,D6ErrorDensity t) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun x : ℝ => (88/9)/Real.sqrt x)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using D6ErrorDensity_tail_bound hx
  · exact tendsto_const_nhds.div_atTop real_sqrt_tendsto_atTop

theorem T6_log_isBigO :
    (fun x : ℝ => T6 x-T6LogPolynomial x-T6EulerConstant)
      =O[atTop] (fun x : ℝ => (Real.sqrt x)⁻¹) := by
  apply IsBigO.of_bound (44/3)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg x)),
    div_eq_mul_inv] using T6_log_error hx

theorem T6_log_tendsto :
    Tendsto (fun x : ℝ => T6 x-T6LogPolynomial x) atTop (𝓝 T6EulerConstant) := by
  have hz : Tendsto (fun x : ℝ => T6 x-T6LogPolynomial x-T6EulerConstant)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => (44/3)/Real.sqrt x)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      simpa only [Real.norm_eq_abs] using T6_log_error hx
    · exact tendsto_const_nhds.div_atTop real_sqrt_tendsto_atTop
  simpa only [sub_add_cancel,zero_add] using hz.add_const T6EulerConstant

theorem T6_log_expanded_tendsto :
    Tendsto (fun x : ℝ => T6 x-(Real.log x)^2/18-
      (2*sixWheelEulerConstant/3)*Real.log x) atTop (𝓝 T6EulerConstant) := by
  simpa only [T6LogPolynomial,sub_add_eq_sub_sub] using T6_log_tendsto

/-- The constant term is uniquely characterized by the limiting remainder. -/
theorem T6EulerConstant_unique {C : ℝ}
    (hC : Tendsto (fun x : ℝ => T6 x-T6LogPolynomial x) atTop (𝓝 C)) :
    C=T6EulerConstant := tendsto_nhds_unique hC T6_log_tendsto

end
end TwinJacobsthal
