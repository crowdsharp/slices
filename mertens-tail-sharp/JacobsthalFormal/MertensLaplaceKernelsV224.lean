import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The exponential kernels and their exact logarithmic moment. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem mertens_exp_neg_integrable (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi a) := by
  simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi a (by norm_num : (0:ℝ)<1)

/-- The logarithmic moment is evaluated from the proved Gamma derivative. -/
theorem mertens_log_exp_integral :
    (∫ x : ℝ in Ioi 0, Real.log x * Real.exp (-x)) = -Real.eulerMascheroniConstant := by
  have he : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    filter_upwards [(Complex.continuous_re.tendsto 1).eventually
      (lt_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))] with s hs
    exact Complex.Gamma_eq_integral hs
  have hd := (Complex.hasDerivAt_GammaIntegral (by norm_num : (0:ℝ)<(1:ℂ).re)).congr_of_eventuallyEq he
  have hv := hd.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul] at hv
  simp_rw [← Complex.ofReal_mul] at hv
  have hi : (∫ t : ℝ in Ioi 0, ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
      ((∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t) : ℝ) : ℂ) := integral_ofReal
  rw [hi] at hv
  exact_mod_cast hv

theorem mertens_log_exp_integrable :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-x)) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [mertens_log_exp_integral] at hz
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- A reusable integrable majorant for the small-x logarithmic singularity. -/
theorem mertens_laplace_majorant_integrable (K : ℝ) :
    IntegrableOn (fun x : ℝ => (K+|Real.log x|)*Real.exp (-x)) (Ioi 0) := by
  have h := ((mertens_exp_neg_integrable 0).const_mul K).add mertens_log_exp_integrable.norm
  unfold IntegrableOn
  convert h using 1
  funext x
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), add_mul]

end
end JacobsthalFormal
