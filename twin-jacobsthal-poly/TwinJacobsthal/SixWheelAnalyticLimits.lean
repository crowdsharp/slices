import TwinJacobsthal.SixWheelDivisorAsymptotic
import Mathlib.Analysis.Asymptotics.Defs

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem strictHarmonic_log_tendsto :
    Tendsto (fun x : ℝ => strictHarmonic x-Real.log x) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have hz : Tendsto (fun x : ℝ => strictHarmonic x-Real.log x-Real.eulerMascheroniConstant)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => 1/x)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simpa only [Real.norm_eq_abs] using strictHarmonic_log_error hx
    · exact tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sub_add_cancel,zero_add] using hz.add_const Real.eulerMascheroniConstant

theorem wheelHarmonic_log_isBigO :
    (fun x : ℝ => wheelHarmonic x-Real.log x/3-sixWheelEulerConstant)
      =O[atTop] (fun x : ℝ => x⁻¹) := by
  apply IsBigO.of_bound 4
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),div_eq_mul_inv] using
    wheelHarmonic_log_error hx

theorem wheelHarmonic_log_tendsto :
    Tendsto (fun x : ℝ => wheelHarmonic x-Real.log x/3) atTop
      (𝓝 sixWheelEulerConstant) := by
  have hz : Tendsto (fun x : ℝ => wheelHarmonic x-Real.log x/3-sixWheelEulerConstant)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => 4/x)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simpa only [Real.norm_eq_abs] using wheelHarmonic_log_error hx
    · exact tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sub_add_cancel,zero_add] using hz.add_const sixWheelEulerConstant

theorem D6_log_isBigO :
    (fun x : ℝ => D6 x-D6LogMain x) =O[atTop] Real.sqrt := by
  apply IsBigO.of_bound (44/9)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg x)] using
    D6_log_error_sqrt hx

theorem D6_normalized_log_error {x : ℝ} (hx : 1≤x) :
    |D6 x/x-Real.log x/9-(2*sixWheelEulerConstant/3-1/9)|≤(44/9)/Real.sqrt x := by
  have hx0 : 0<x := by linarith
  calc
    _ = |(D6 x-D6LogMain x)/x| := by
      apply congrArg abs
      rw [D6LogMain]
      field_simp [hx0.ne']
      ring
    _ = |D6 x-D6LogMain x|/x := by rw [abs_div,abs_of_pos hx0]
    _ ≤ ((44/9)*Real.sqrt x)/x :=
      div_le_div_of_nonneg_right (D6_log_error_sqrt hx) hx0.le
    _ = (44/9)/Real.sqrt x := by rw [mul_div_assoc,Real.sqrt_div_self']; ring

theorem real_sqrt_tendsto_atTop : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop ((max 0 b)^2)] with x hx
  have h := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq (le_max_left 0 b)] at h
  exact (le_max_right 0 b).trans h

theorem D6_normalized_log_tendsto :
    Tendsto (fun x : ℝ => D6 x/x-Real.log x/9) atTop
      (𝓝 (2*sixWheelEulerConstant/3-1/9)) := by
  have hz : Tendsto (fun x : ℝ => D6 x/x-Real.log x/9-(2*sixWheelEulerConstant/3-1/9))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => (44/9)/Real.sqrt x)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      simpa only [Real.norm_eq_abs] using D6_normalized_log_error hx
    · exact tendsto_const_nhds.div_atTop real_sqrt_tendsto_atTop
  simpa only [sub_add_cancel,zero_add] using hz.add_const (2*sixWheelEulerConstant/3-1/9)

end
end TwinJacobsthal
