import Pass50ShiftIntegral

namespace TwinBrunSieve.Certificate50
open Set MeasureTheory
open Certificate48 Certificate49

theorem sine_frequency_integral {k : ℝ} (hk : k ≠ 0) :
    (∫ v in (0 : ℝ)..1, Real.sin (k*v)) = (1-Real.cos k)/k := by
  rw [intervalIntegral.integral_comp_mul_left _ hk,integral_sin]
  simp [div_eq_mul_inv,mul_comm]

theorem weighted_cosine_frequency_integral {k : ℝ} (hk : k ≠ 0) :
    (∫ v in (0 : ℝ)..1, (1-v)*Real.cos (k*v)) = (1-Real.cos k)/k^2 := by
  have hd (v : ℝ) : HasDerivAt
      (fun u : ℝ => (1-u)*Real.sin (k*u)/k-Real.cos (k*u)/k^2)
      ((1-v)*Real.cos (k*v)) v := by
    have hi := hasDerivAt_id v
    have h := (((hi.const_sub 1).mul (hi.const_mul k).sin).div_const k).sub
      ((hi.const_mul k).cos.div_const (k^2))
    convert h using 1
    dsimp only [id_eq]
    field_simp
    ring
  have hc : Continuous (fun v : ℝ => (1-v)*Real.cos (k*v)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hc.intervalIntegrable (μ := volume) 0 1)
  convert h using 1
  simp only [sub_self,mul_one,zero_mul,zero_div,mul_zero,Real.sin_zero,Real.cos_zero,sub_zero]
  ring

theorem shift_integrand_decomposition (x v : ℝ) :
    4*(((1-v)*Real.cos (Real.pi*v)+Real.sin (Real.pi*v)/Real.pi)*
      Real.cos ((2*x+1)*Real.pi*v)) =
    2*((1-v)*Real.cos (2*Real.pi*(x+1)*v))+
      2*((1-v)*Real.cos (2*Real.pi*x*v))+
      (2/Real.pi)*Real.sin (2*Real.pi*(x+1)*v)-
      (2/Real.pi)*Real.sin (2*Real.pi*x*v) := by
  have hc := Real.two_mul_cos_mul_cos (Real.pi*v) ((2*x+1)*Real.pi*v)
  have hs := Real.two_mul_sin_mul_cos (Real.pi*v) ((2*x+1)*Real.pi*v)
  have hm : Real.pi*v-(2*x+1)*Real.pi*v = -(2*Real.pi*x*v) := by ring
  have hp : Real.pi*v+(2*x+1)*Real.pi*v = 2*Real.pi*(x+1)*v := by ring
  rw [hm,hp,Real.cos_neg] at hc
  rw [hm,hp,Real.sin_neg] at hs
  linear_combination (2*(1-v))*hc+(2/Real.pi)*hs

theorem signPrimitive_increment_elementary {x : ℝ} (hx : 0 < x) :
    signPrimitive (x+1)-signPrimitive x =
      2*((1-Real.cos (2*Real.pi*(x+1)))/(2*Real.pi*(x+1))^2)+
      2*((1-Real.cos (2*Real.pi*x))/(2*Real.pi*x)^2)+
      (2/Real.pi)*((1-Real.cos (2*Real.pi*(x+1)))/(2*Real.pi*(x+1)))-
      (2/Real.pi)*((1-Real.cos (2*Real.pi*x))/(2*Real.pi*x)) := by
  have hx1 : 0 < x+1 := by linarith
  have ha : 2*Real.pi*(x+1) ≠ 0 := ne_of_gt (by positivity)
  have hb : 2*Real.pi*x ≠ 0 := ne_of_gt (by positivity)
  have hca : Continuous (fun v : ℝ => 2*((1-v)*Real.cos (2*Real.pi*(x+1)*v))) := by fun_prop
  have hcb : Continuous (fun v : ℝ => 2*((1-v)*Real.cos (2*Real.pi*x*v))) := by fun_prop
  have hsa : Continuous (fun v : ℝ => (2/Real.pi)*Real.sin (2*Real.pi*(x+1)*v)) := by fun_prop
  have hsb : Continuous (fun v : ℝ => (2/Real.pi)*Real.sin (2*Real.pi*x*v)) := by fun_prop
  rw [signPrimitive_increment_regular,← intervalIntegral.integral_const_mul]
  simp_rw [shift_integrand_decomposition]
  rw [intervalIntegral.integral_sub (((hca.add hcb).add hsa).intervalIntegrable 0 1) (hsb.intervalIntegrable 0 1),
    intervalIntegral.integral_add ((hca.add hcb).intervalIntegrable 0 1) (hsa.intervalIntegrable 0 1),
    intervalIntegral.integral_add (hca.intervalIntegrable 0 1) (hcb.intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [weighted_cosine_frequency_integral ha,weighted_cosine_frequency_integral hb,
    sine_frequency_integral ha,sine_frequency_integral hb]

/-- Exact positive shift formula for the actual primitive, derived from its Fourier integral. -/
theorem signPrimitive_increment_formula {x : ℝ} (hx : 0 < x) :
    signPrimitive (x+1)-signPrimitive x =
      (Real.sin (Real.pi*x))^2/(Real.pi^2*x^2*(x+1)^2) := by
  rw [signPrimitive_increment_elementary hx]
  have hx0 := ne_of_gt hx
  have hx1 : x+1 ≠ 0 := ne_of_gt (by linarith : 0 < x+1)
  rw [show 2*Real.pi*(x+1) = 2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi]
  have hc : 1-Real.cos (2*Real.pi*x) = 2*(Real.sin (Real.pi*x))^2 := by
    rw [show 2*Real.pi*x = 2*(Real.pi*x) by ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x)]
  rw [hc]
  field_simp
  ring

end TwinBrunSieve.Certificate50
