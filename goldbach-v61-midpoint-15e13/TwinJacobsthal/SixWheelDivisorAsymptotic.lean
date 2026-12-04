import TwinJacobsthal.SixWheelHarmonic

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The two explicit main terms of the six-wheel divisor summatory function. -/
def D6LogMain (x : ℝ) : ℝ :=
  x*Real.log x/9+(2*sixWheelEulerConstant/3-1/9)*x

/-- The manuscript's mod-six divisor asymptotic with a concrete uniform remainder. -/
theorem D6_log_error {x : ℝ} (hx : 1≤x) :
    |D6 x-D6LogMain x|≤(32/9)*Real.sqrt x+4/3 := by
  have hx0 : 0<x := by linarith
  have hr : 0<Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs := Real.sq_sqrt hx0.le
  have ha := D6_harmonic_error_sqrt hx
  have hb := wheelHarmonic_log_error hr
  have hc : 0≤2*x/3 := by positivity
  have he : D6 x-D6LogMain x=
      (D6 x-(2*x/3)*wheelHarmonic (Real.sqrt x)+x/9)+
      (2*x/3)*(wheelHarmonic (Real.sqrt x)-Real.log (Real.sqrt x)/3-sixWheelEulerConstant) := by
    rw [Real.log_sqrt hx0.le,D6LogMain]
    ring
  rw [he]
  calc
    _ ≤ |D6 x-(2*x/3)*wheelHarmonic (Real.sqrt x)+x/9|+
      |(2*x/3)*(wheelHarmonic (Real.sqrt x)-Real.log (Real.sqrt x)/3-sixWheelEulerConstant)| :=
      abs_add _ _
    _ ≤ (8/9)*Real.sqrt x+4/3+(2*x/3)*(4/Real.sqrt x) := by
      rw [abs_mul,abs_of_nonneg hc]
      exact add_le_add ha (mul_le_mul_of_nonneg_left hb hc)
    _ = (32/9)*Real.sqrt x+4/3 := by
      field_simp [hr.ne']
      nlinarith

theorem D6_log_bounds {x : ℝ} (hx : 1≤x) :
    D6LogMain x-((32/9)*Real.sqrt x+4/3)≤D6 x ∧
      D6 x≤D6LogMain x+((32/9)*Real.sqrt x+4/3) := by
  have h := abs_le.mp (D6_log_error hx)
  constructor <;> linarith

/-- A single square-root constant, convenient for asymptotic composition. -/
theorem D6_log_error_sqrt {x : ℝ} (hx : 1≤x) :
    |D6 x-D6LogMain x|≤(44/9)*Real.sqrt x := by
  have hr := Real.sqrt_nonneg x
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have h := D6_log_error hx
  have hr1 : 1≤Real.sqrt x := by nlinarith
  linarith

theorem D6_linear_coefficient :
    2*sixWheelEulerConstant/3-1/9=
      (2*Real.eulerMascheroniConstant+2*Real.log 2+Real.log 3-1)/9 := by
  unfold sixWheelEulerConstant
  ring

theorem D6_linear_coefficient_pos : 0<2*sixWheelEulerConstant/3-1/9 := by
  rw [D6_linear_coefficient]
  have hg := Real.one_half_lt_eulerMascheroniConstant
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

end
end TwinJacobsthal
