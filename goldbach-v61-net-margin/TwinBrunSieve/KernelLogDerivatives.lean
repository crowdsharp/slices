import TwinBrunSieve.KernelDifferentiation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinBrunSieve
open Filter
open scoped Topology

/-- The second derivative is a derivative of the actual first derivative,
not merely a separately defined second-moment series. -/
theorem kernelMomentSeries_second_hasDerivAt (k : ℕ) {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    HasDerivAt (deriv (kernelMomentSeries k)) (kernelMomentSeries (k+2) s) s := by
  have h := (kernelMomentSeries_hasDerivAt (k+1) hs).neg
  have he : deriv (kernelMomentSeries k) =ᶠ[𝓝 s] (fun t => -kernelMomentSeries (k+1) t) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact kernelMomentSeries_deriv k ht
  simpa only [neg_neg,Nat.add_assoc,show 1+1=2 from rfl] using h.congr_of_eventuallyEq he

theorem kernelDirichlet_second_deriv_zero :
    deriv (deriv kernelDirichlet) 0 = kernelMoment 2 := by
  change deriv (deriv (kernelMomentSeries 0)) 0 = _
  rw [(kernelMomentSeries_second_hasDerivAt 0 (s:=0) (by norm_num)).deriv]
  exact kernelMomentSeries_zero 2

theorem kernelDirichlet_zero_pos : 0 < kernelDirichlet 0 := by
  rw [kernelDirichlet,kernelMomentSeries_zero]
  exact kernelMoment_zero_pos

noncomputable def kernelLogDirichlet (s : ℝ) : ℝ := Real.log (kernelDirichlet s)
noncomputable def kernelLogSlope : ℝ := deriv kernelLogDirichlet 0
noncomputable def kernelLogCurvature : ℝ := deriv (deriv kernelLogDirichlet) 0

theorem kernelLogDirichlet_hasDerivAt {s : ℝ} (hs : -(1/2 : ℝ)<s)
    (hn : kernelDirichlet s ≠ 0) :
    HasDerivAt kernelLogDirichlet (-kernelMomentSeries 1 s/kernelDirichlet s) s :=
  (kernelDirichlet_hasDerivAt hs).log hn

theorem kernelLogSlope_eq : kernelLogSlope = -kernelMoment 1/kernelMoment 0 := by
  rw [kernelLogSlope,(kernelLogDirichlet_hasDerivAt (s:=0) (by norm_num)
    (ne_of_gt kernelDirichlet_zero_pos)).deriv]
  simp only [kernelDirichlet,kernelMomentSeries_zero]

theorem kernelLogDirichlet_second_hasDerivAt :
    HasDerivAt (deriv kernelLogDirichlet)
      ((kernelMoment 2*kernelMoment 0-(kernelMoment 1)^2)/(kernelMoment 0)^2) 0 := by
  have hs : -(1/2 : ℝ)<0 := by norm_num
  have hn : kernelDirichlet 0 ≠ 0 := ne_of_gt kernelDirichlet_zero_pos
  have h := ((kernelMomentSeries_hasDerivAt 1 hs).neg).div (kernelDirichlet_hasDerivAt hs) hn
  have he : deriv kernelLogDirichlet =ᶠ[𝓝 (0 : ℝ)]
      (fun t => -kernelMomentSeries 1 t/kernelDirichlet t) := by
    have he0 := (kernelDirichlet_hasDerivAt hs).continuousAt.eventually_ne hn
    filter_upwards [Ioi_mem_nhds hs,he0] with t ht ht0
    exact (kernelLogDirichlet_hasDerivAt ht ht0).deriv
  have hh := h.congr_of_eventuallyEq he
  convert hh using 1
  simp only [kernelDirichlet,kernelMomentSeries_zero,neg_neg]
  ring

theorem kernelLogCurvature_eq : kernelLogCurvature =
    (kernelMoment 2*kernelMoment 0-(kernelMoment 1)^2)/(kernelMoment 0)^2 :=
  kernelLogDirichlet_second_hasDerivAt.deriv

/-- First moment identification with the actual logarithmic derivative. -/
theorem kernelMoment_one_logSlope : kernelMoment 1 = -kernelLogSlope*kernelMoment 0 := by
  rw [kernelLogSlope_eq]
  field_simp [ne_of_gt kernelMoment_zero_pos]

/-- Second moment identification with the actual first two logarithmic derivatives. -/
theorem kernelMoment_two_logCurvature :
    kernelMoment 2 = (kernelLogSlope^2+kernelLogCurvature)*kernelMoment 0 := by
  rw [kernelLogSlope_eq,kernelLogCurvature_eq]
  field_simp [ne_of_gt kernelMoment_zero_pos]
  ring

/-- Unconditional Laurent normalization in terms of actual logarithmic
Dirichlet derivatives. Their explicit prime-sum evaluations remain separate. -/
theorem kernelLaurentPolynomial_log_derivatives (b c t : ℝ) :
    kernelLaurentPolynomial b c t = (1/(12*twinConstant))*
      (t^2+2*(kernelLogSlope+b)*t+(kernelLogSlope+b)^2+kernelLogCurvature-b^2+2*c) :=
  kernelLaurentPolynomial_twin_normalized b c kernelLogSlope kernelLogCurvature t
    kernelMoment_one_logSlope kernelMoment_two_logCurvature

theorem kernelLaurentPolynomial_stieltjes_form (γ₀ γ₁ t : ℝ) :
    kernelLaurentPolynomial (2*γ₀) (γ₀^2-2*γ₁) t = (1/(12*twinConstant))*
      (t^2+2*(kernelLogSlope+2*γ₀)*t+(kernelLogSlope+2*γ₀)^2+
        kernelLogCurvature-2*γ₀^2-4*γ₁) := by
  rw [kernelLaurentPolynomial_log_derivatives]
  ring

end TwinBrunSieve
