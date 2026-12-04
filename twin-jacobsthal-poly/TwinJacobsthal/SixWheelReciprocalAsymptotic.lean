import TwinJacobsthal.SixWheelErrorIntegral

open MeasureTheory Filter Set
namespace TwinJacobsthal
noncomputable section

def D6IntegratedMain (x : ℝ) : ℝ :=
  (Real.log x)^2/18+(2*sixWheelEulerConstant/3-1/9)*Real.log x

/-- The nonconstant terms of the six-wheel reciprocal divisor asymptotic. -/
def T6LogPolynomial (x : ℝ) : ℝ :=
  (Real.log x)^2/18+(2*sixWheelEulerConstant/3)*Real.log x

/-- A real constant specified by an absolutely convergent error integral. -/
def T6EulerConstant : ℝ :=
  (2*sixWheelEulerConstant/3-1/9)+∫ t in Ioi (1:ℝ),D6ErrorDensity t

theorem hasDerivAt_D6IntegratedMain {x : ℝ} (hx : 0<x) :
    HasDerivAt D6IntegratedMain (D6LogMain x/x^2) x := by
  have h := (((Real.hasDerivAt_log hx.ne').pow 2).div_const 18).add
    ((Real.hasDerivAt_log hx.ne').const_mul (2*sixWheelEulerConstant/3-1/9))
  convert h using 1
  dsimp [D6LogMain]
  field_simp [hx.ne']
  ring

theorem integrableOn_D6LogMain_div {a b : ℝ} (ha : 0<a) :
    IntegrableOn (fun t => D6LogMain t/t^2) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht0 : t≠0 := ne_of_gt (ha.trans_le ht.1)
  exact ((((continuousAt_id.mul (Real.continuousAt_log ht0)).div_const 9).add
    (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt

theorem integral_D6LogMain_div {x : ℝ} (hx : 1≤x) :
    (∫ t in Ioc 1 x,D6LogMain t/t^2)=D6IntegratedMain x := by
  have hi : IntervalIntegrable (fun t => D6LogMain t/t^2) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (integrableOn_D6LogMain_div (by norm_num))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=D6IntegratedMain) (f':=fun t => D6LogMain t/t^2)
    (fun t ht => hasDerivAt_D6IntegratedMain (by
      rw [uIcc_of_le hx] at ht
      linarith [ht.1])) hi
  rw [intervalIntegral.integral_of_le hx] at h
  simpa [D6IntegratedMain] using h

theorem integral_D6_div_split {x : ℝ} (hx : 1≤x) :
    (∫ t in Ioc 1 x,D6 t/t^2)=
      D6IntegratedMain x+∫ t in Ioc 1 x,D6ErrorDensity t := by
  have hm := (integrableOn_D6LogMain_div (b:=x) (by norm_num : (0:ℝ)<1)).mono_set
    (Ioc_subset_Icc_self : Ioc (1:ℝ) x⊆Icc 1 x)
  have he := (integrableOn_D6ErrorDensity (le_refl (1:ℝ))).mono_set
    (Ioc_subset_Ioi_self : Ioc (1:ℝ) x⊆Ioi 1)
  calc
    _ = ∫ t in Ioc 1 x,(D6LogMain t/t^2+D6ErrorDensity t) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      unfold D6ErrorDensity D6Remainder
      ring
    _ = (∫ t in Ioc 1 x,D6LogMain t/t^2)+(∫ t in Ioc 1 x,D6ErrorDensity t) :=
      integral_add hm he
    _ = _ := by rw [integral_D6LogMain_div hx]

theorem T6_finite_expansion {x : ℝ} (hx : 1≤x) :
    T6 x=T6LogPolynomial x+(2*sixWheelEulerConstant/3-1/9)+
      D6Remainder x/x+∫ t in Ioc 1 x,D6ErrorDensity t := by
  rw [T6_abel hx,integral_D6_div_split hx]
  unfold T6LogPolynomial D6IntegratedMain D6Remainder D6LogMain
  have hx0 : x≠0 := by linarith
  field_simp [hx0]
  ring

/-- Exact remainder: one endpoint term minus the convergent integral tail. -/
theorem T6_remainder_identity {x : ℝ} (hx : 1≤x) :
    T6 x-T6LogPolynomial x-T6EulerConstant=
      D6Remainder x/x-∫ t in Ioi x,D6ErrorDensity t := by
  rw [T6_finite_expansion hx,T6EulerConstant,D6ErrorDensity_split hx]
  ring

theorem D6Remainder_div_bound {x : ℝ} (hx : 1≤x) :
    |D6Remainder x/x|≤(44/9)/Real.sqrt x := by
  have hx0 : 0<x := by linarith
  rw [abs_div,abs_of_pos hx0]
  calc
    _ ≤ ((44/9)*Real.sqrt x)/x :=
      div_le_div_of_nonneg_right (D6_log_error_sqrt hx) hx0.le
    _ = _ := by rw [mul_div_assoc,Real.sqrt_div_self']; ring

/-- Full logarithmic expansion of T6, with an explicit error for all real x>=1. -/
theorem T6_log_error {x : ℝ} (hx : 1≤x) :
    |T6 x-T6LogPolynomial x-T6EulerConstant|≤(44/3)/Real.sqrt x := by
  rw [T6_remainder_identity hx]
  calc
    _ ≤ |D6Remainder x/x|+|∫ t in Ioi x,D6ErrorDensity t| := abs_sub _ _
    _ ≤ (44/9)/Real.sqrt x+(88/9)/Real.sqrt x :=
      add_le_add (D6Remainder_div_bound hx) (D6ErrorDensity_tail_bound hx)
    _ = _ := by ring

theorem T6_log_bounds {x : ℝ} (hx : 1≤x) :
    T6LogPolynomial x+T6EulerConstant-(44/3)/Real.sqrt x≤T6 x ∧
      T6 x≤T6LogPolynomial x+T6EulerConstant+(44/3)/Real.sqrt x := by
  have h := abs_le.mp (T6_log_error hx)
  constructor <;> linarith

/-- Any exact finite value gives a rigorous enclosure for the constant term. -/
theorem T6_constant_enclosure {x : ℝ} (hx : 1≤x) :
    |T6EulerConstant-(T6 x-T6LogPolynomial x)|≤(44/3)/Real.sqrt x := by
  rw [abs_sub_comm]
  exact T6_log_error hx

end
end TwinJacobsthal
