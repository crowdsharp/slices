import Pass55EnergyParts

namespace TwinBrunSieve.Certificate55
open Set MeasureTheory
open Certificate54

/-- Exact elementary oscillatory integral, proved from an explicit antiderivative. -/
theorem weighted_cosine_square_integral {k : ℝ} (hk : k ≠ 0) :
    (∫ v in (0 : ℝ)..1, (1-v)^2*Real.cos (k*v)) =
      (2/k^2)*(1-Real.sin k/k) := by
  let f : ℝ → ℝ := fun v => ((1-v)^2/k-2/k^3)*Real.sin (k*v)-
    (2*(1-v)/k^2)*Real.cos (k*v)
  have hd (v : ℝ) : HasDerivAt f ((1-v)^2*Real.cos (k*v)) v := by
    have hi := hasDerivAt_id v
    have h := (((((hi.const_sub 1).pow 2).div_const k).sub_const (2/k^3)).mul
      (hi.const_mul k).sin).sub
      ((((hi.const_sub 1).const_mul 2).div_const (k^2)).mul (hi.const_mul k).cos)
    convert h using 1
    dsimp only [id_eq]
    field_simp
    ring
  have hc : Continuous (fun v : ℝ => (1-v)^2*Real.cos (k*v)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hc.intervalIntegrable (μ := volume) 0 1)
  rw [h]
  dsimp only [f]
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_sub,mul_one,mul_zero,
    Real.sin_zero,Real.cos_zero,sub_zero]
  field_simp
  ring

theorem triangleEnergy_eq_cosine_integral (ell : ℝ) :
    triangleEnergy ell = 1/6+(1/2)*(∫ v in (0 : ℝ)..1,
      (1-v)^2*Real.cos ((2*Real.pi*ell)*v)) := by
  have hp : Continuous (fun v : ℝ => (1-v)^2) := by fun_prop
  have hc : Continuous (fun v : ℝ => (1-v)^2*Real.cos ((2*Real.pi*ell)*v)) := by fun_prop
  have he : (∫ v in (0 : ℝ)..1, (trianglePart ell v)^2) =
      ∫ v in (0 : ℝ)..1, (1/2)*(1-v)^2+
        (1/2)*((1-v)^2*Real.cos ((2*Real.pi*ell)*v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only [trianglePart]
    rw [show (2*Real.pi*ell)*v = 2*(Real.pi*ell*v) by ring,Real.cos_two_mul]
    ring
  rw [triangleEnergy,he,intervalIntegral.integral_add
    ((continuous_const.mul hp).intervalIntegrable (μ := volume) 0 1)
    ((continuous_const.mul hc).intervalIntegrable (μ := volume) 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hpoly : (∫ v in (0 : ℝ)..1, (1-v)^2) = 1/3 := by
    simpa using polynomial_energy_integral 0
  rw [hpoly]
  ring

/-- Exact triangular part at every nonzero length; no asymptotic approximation. -/
theorem triangleEnergy_exact {ell : ℝ} (hell : ell ≠ 0) :
    triangleEnergy ell = 1/6+
      (1-Real.sin (2*Real.pi*ell)/(2*Real.pi*ell))/(2*Real.pi*ell)^2 := by
  rw [triangleEnergy_eq_cosine_integral,weighted_cosine_square_integral
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hell)]
  ring

theorem sine_quotient_abs_le_one {k : ℝ} (hk : k ≠ 0) : |Real.sin k/k| ≤ 1 := by
  rw [abs_div]
  exact (div_le_one (abs_pos.mpr hk)).mpr Real.abs_sin_le_abs

end TwinBrunSieve.Certificate55
