import TwinBrunSieve.KernelDifferentiation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinBrunSieve
open Filter
open scoped Topology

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

end TwinBrunSieve
