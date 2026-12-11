import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Montgomery–GUE Total Pair-Correlation Deficit ∫₀^∞ (sin(πu)/(πu))² du = C (`integral_{0}^{infty} (sin(pi * u) / (pi * u))^2 du = C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  (∫ u in Set.Ioi (0 : ℝ), (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2) = C

end SharpBounds

namespace SharpBounds
open MeasureTheory Set Real Filter
private noncomputable def K (y x : ℝ) := y * (exp (-y*x) - exp (-y*x)*cos x)
private lemma Kpos {y : ℝ} (hy : 0<y) (x : ℝ) : 0 ≤ K y x := by
  unfold K
  exact mul_nonneg hy.le (sub_nonneg.mpr (mul_le_of_le_one_right (exp_pos _).le (cos_le_one x)))
private lemma cosPart (y : ℝ) (x : ℝ) :
    (Complex.exp ((⟨-y,1⟩ : ℂ) * (x:ℂ))).re = exp (-y*x)*cos x := by
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
private lemma inner {y : ℝ} (hy : 0<y) :
    IntegrableOn (K y) (Ioi 0) ∧ (∫ x in Ioi 0, K y x) = (1+y^2)⁻¹ := by
  let a : ℂ := ⟨-y,1⟩
  have ha : a.re < 0 := neg_lt_zero.mpr hy
  have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0
  have hz := integrableOn_exp_mul_complex_Ioi ha 0
  have hc : IntegrableOn (fun x => exp (-y*x)*cos x) (Ioi 0) := by
    have h := hz.re
    change IntegrableOn (fun x:ℝ => (Complex.exp (a*(x:ℂ))).re) (Ioi 0) at h
    simpa only [a, cosPart] using h
  have hcval : (∫ x in Ioi 0, exp (-y*x)*cos x) = y/(1+y^2) := by
    simp_rw [← cosPart]
    change (∫ x : ℝ in Ioi 0, RCLike.re (Complex.exp (a*(x:ℂ)))) = _
    rw [integral_re hz, integral_exp_mul_complex_Ioi ha]
    simp [a, Complex.div_re, Complex.normSq_apply]
    <;> ring
  refine ⟨(he.sub hc).const_mul y, ?_⟩
  unfold K
  rw [integral_const_mul,integral_sub he hc, hcval, integral_exp_mul_Ioi (neg_lt_zero.mpr hy)]
  simp only [mul_zero,exp_zero]
  field_simp [hy.ne',show 1+y^2 ≠ 0 by positivity]
  <;> ring
private lemma other {x : ℝ} (hx : 0<x) :
    (∫ y in Ioi 0, K y x) = (1-cos x)/x^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hx
  norm_num [Real.Gamma_nat_eq_factorial] at h
  calc
    _ = (∫ y in Ioi 0, y*exp (-(x*y))) * (1-cos x) := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      simp only [K,neg_mul,mul_comm x y]
      ring
    _ = _ := by rw [h]; ring
theorem target_bound : target_pred (1/2) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    apply Continuous.aestronglyMeasurable
    unfold K Function.uncurry
    fun_prop
  have good : ∀ᵐ y ∂μ, 0<y := ae_restrict_mem measurableSet_Ioi
  have hprod : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine (integrable_prod_iff meas).2 ⟨good.mono (fun y hy => (inner hy).1),?_⟩
    apply integrable_inv_one_add_sq.integrableOn.congr
    filter_upwards [good] with y hy
    change (1+y^2)⁻¹ = ∫ x in Ioi 0, ‖K y x‖
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (Kpos hy _)]
    exact (inner hy).2.symm
  have hmain : (∫ x in Ioi 0, (1-cos x)/x^2) = π/2 := by
    calc
      _ = ∫ x in Ioi 0, ∫ y in Ioi 0, K y x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => (other hx).symm
      _ = ∫ y in Ioi 0, ∫ x in Ioi 0, K y x := (integral_integral_swap hprod).symm
      _ = ∫ y in Ioi 0, (1+y^2)⁻¹ := setIntegral_congr_fun measurableSet_Ioi fun y hy => (inner hy).2
      _ = _ := by simp
  have sc := integral_comp_mul_left_Ioi (fun x : ℝ => (1-cos x)/x^2) 0 (by positivity : 0<2*π)
  simp only [mul_zero,hmain,smul_eq_mul] at sc
  unfold target_pred
  calc
    _ = 2*(∫ u in Ioi 0, (1-cos (2*π*u))/(2*π*u)^2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [show 2*π*u=2*(π*u) by ring, Real.cos_two_mul_eq_one_sub]
      field_simp [Real.pi_ne_zero, (show 0<u from hu).ne']
      <;> ring
    _ = _ := by rw [sc]; field_simp [Real.pi_ne_zero] <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
