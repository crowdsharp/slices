import V6AdaptiveEnvelope
import JacobsthalFormal.ZetaSharpenedStripContourV225
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal.V6Transfer
open Set Metric Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section

def cAdaptive : ℝ := 1+zetaLocalRemainderCoefficientSharp*bAdaptive

theorem bAdaptive_upper_precise : bAdaptive≤(7/5:ℝ) := by norm_num [bAdaptive]
theorem adaptiveEnvelope_le_self (t : ℝ) : adaptiveEnvelope t≤adaptiveEnvelope t := le_rfl
def adaptiveCertifiedOuter (t : ℝ) : ℝ :=
  (Real.pi^2/15)*Real.sqrt (1+t^2)*Real.exp (adaptiveEnvelope t)
theorem adaptiveCertifiedOuter_div_center (t : ℝ) :
    adaptiveCertifiedOuter t/((Real.pi^2/15)*Real.sqrt (1+t^2))=Real.exp (adaptiveEnvelope t) := by
  have h : (Real.pi^2/15)*Real.sqrt (1+t^2)≠0 := by positivity
  unfold adaptiveCertifiedOuter
  exact mul_div_cancel_left₀ _ h
theorem zetaPoleRemoved_disk_upper_certified_adaptive (t : ℝ) {z : ℂ}
    (hz : z∈closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved z‖≤adaptiveCertifiedOuter t :=
  (zetaPoleRemoved_disk_upper_adaptive t hz).trans (adaptiveOuterBound_le_center_mul_exp t)
theorem zetaReflectedFunction_disk_upper_certified_adaptive (t : ℝ) {z : ℂ}
    (hz : z∈closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖≤adaptiveCertifiedOuter t := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (zetaReflectedFunction_differentiable _).differentiableOn.diffContOnCl
  · rw [frontier_ball _ (by norm_num : (3/2:ℝ)≠0)]
    intro w hw
    rw [zetaReflectedFunction_boundary_norm hw]
    exact zetaPoleRemoved_disk_upper_certified_adaptive t (sphere_subset_closedBall hw)
  · rwa [closure_ball _ (by norm_num : (3/2:ℝ)≠0)]

theorem cAdaptive_pos : 0 < cAdaptive := by
  unfold cAdaptive
  have := bAdaptive_pos
  have := zetaLocalRemainderCoefficientSharp_pos
  positivity

theorem cAdaptive_upper_precise : cAdaptive ≤ (67:ℝ) := by
  have hlog : (2 / 11 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
    have h := Real.sum_range_le_log_div (x := 1 / 11) (by norm_num) (by norm_num) 1
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hK : zetaLocalRemainderCoefficientSharp ≤ (375 / 8 : ℝ) := by
    unfold zetaLocalRemainderCoefficientSharp
    have hlogPos : 0 < Real.log (6 / 5 : ℝ) := by linarith only [hlog]
    have hquot : (5 / 4 : ℝ) / Real.log (6 / 5 : ℝ) ≤ 55 / 8 :=
      (div_le_iff₀ hlogPos).mpr (by linarith only [hlog])
    linarith only [hquot]
  unfold cAdaptive
  have hmul := mul_le_mul hK bAdaptive_upper_precise bAdaptive_pos.le (by norm_num)
  linarith only [hmul]

theorem reflected_center_lower_adaptive (t : ℝ) :
    (Real.pi^2/15:ℝ)*Real.sqrt (1+t^2) ≤ ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) ((2:ℂ)+Complex.I*t)‖ :=
  (zetaPoleRemoved_center_lower_two_squarefree t).trans (zetaReflectedFunction_center_ge _)

theorem zetaReflectedFunction_logDerivative_bound_sharp_adaptive (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      40 * adaptiveEnvelope t := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := adaptiveEnvelope t
  have hB : 0 < B := adaptiveEnvelope_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re ≤ B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) := closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by positivity : (0:ℝ) < (Real.pi^2/15)*Real.sqrt (1+t^2))
      (reflected_center_lower_adaptive t) (zetaReflectedFunction_disk_upper_certified_adaptive t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    simpa only [adaptiveCertifiedOuter_div_center,Real.log_exp] using h
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (1:ℝ) < 5/4)
    hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hb
  exact hb.trans_eq (by ring)

theorem zetaDiskZeroCount_le_adaptive (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4):ℝ) ≤ adaptiveEnvelope t/Real.log (6/5) := by
  have h := entire_disk_zero_count_log zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) ((2:ℂ)+Complex.I*t)
    (r := 5/4) (R := 3/2) (L := (Real.pi^2/15)*Real.sqrt (1+t^2))
    (M := adaptiveCertifiedOuter t) (by norm_num) (by norm_num)
    (by positivity) (zetaPoleRemoved_center_lower_two_squarefree t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1)
    (fun z hz => zetaPoleRemoved_disk_upper_certified_adaptive t (sphere_subset_closedBall hz))
  rw [adaptiveCertifiedOuter_div_center,Real.log_exp, show (3/2:ℝ)/(5/4)=6/5 by norm_num] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<6/5))).mpr h

theorem zetaReflectedCorrection_log_bound_adaptive (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z‖ ≤
      (5/4:ℝ)*(adaptiveEnvelope t/Real.log (6/5)) := by
  have h := reflectedZeroCorrection_norm_le
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros _ a _).mp ha).1)
    (mem_closedBall_iff_norm.mp hz)
  exact h.trans (mul_le_mul_of_nonneg_left (zetaDiskZeroCount_le_adaptive t) (by norm_num))

theorem zetaLocalAnalyticRemainder_log_bound_adaptive (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      zetaLocalRemainderCoefficientSharp*adaptiveEnvelope t := by
  have h := norm_sub_le
    (-deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/zetaReflectedFunction ((2:ℂ)+Complex.I*t) z)
    (reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z)
  simp only [neg_div,norm_neg] at h
  have h2 := h.trans (add_le_add (zetaReflectedFunction_logDerivative_bound_sharp_adaptive t hz)
    (zetaReflectedCorrection_log_bound_adaptive t hz))
  unfold zetaLocalRemainderCoefficientSharp
  convert h2 using 1 <;> (try unfold zetaLocalAnalyticRemainder) <;> ring

end
end JacobsthalFormal.V6Transfer

namespace JacobsthalFormal.V6Transfer.EnvelopeTransfer
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section
def zetaLocalRemainderCoefficientSharp : ℝ := 40 + (5/4:ℝ) / Real.log (6/5)

def zetaLocalErrorBudgetSharp (t : ℝ) : ℝ :=
  1 + zetaLocalRemainderCoefficientSharp * adaptiveEnvelope (t)

def zetaZeroFreeWidthSharp (t : ℝ) : ℝ := 1 / (1000 * zetaLocalErrorBudgetSharp t)

theorem zetaLocalRemainderCoefficientSharp_pos : 0 < zetaLocalRemainderCoefficientSharp := by
  have h : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaLocalRemainderCoefficientSharp
  positivity

theorem zetaLocalRemainderCoefficientSharp_lt_orig :
    zetaLocalRemainderCoefficientSharp < zetaLocalRemainderCoefficient := by
  unfold zetaLocalRemainderCoefficientSharp zetaLocalRemainderCoefficient
  linarith

theorem zetaLocalAnalyticRemainder_log_bound_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      zetaLocalRemainderCoefficientSharp * adaptiveEnvelope (t) := by
  exact (zetaLocalAnalyticRemainder_log_bound_adaptive t hz).trans
    (mul_le_mul_of_nonneg_left (adaptiveEnvelope_le_self t)
      JacobsthalFormal.zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaNegativeLogDerivative_local_error_bound_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    ‖zetaNegativeLogDerivative z - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a))‖ ≤
      zetaLocalRemainderCoefficientSharp * adaptiveEnvelope (t) := by
  rw [zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp hn, add_sub_cancel_left]
  exact zetaLocalAnalyticRemainder_log_bound_sharp t hz

theorem zetaLocalErrorBudgetSharp_ge_one (t : ℝ) : 1 ≤ zetaLocalErrorBudgetSharp t := by
  have h := mul_pos zetaLocalRemainderCoefficientSharp_pos (adaptiveEnvelope_pos t)
  unfold zetaLocalErrorBudgetSharp
  linarith

theorem zetaLocalErrorBudgetSharp_zero_le (t : ℝ) :
    zetaLocalErrorBudgetSharp 0 ≤ zetaLocalErrorBudgetSharp t := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (adaptiveEnvelope_zero_le t)
    zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaLocalErrorBudgetSharp_double_le (t : ℝ) :
    zetaLocalErrorBudgetSharp (2*t) ≤ 2 * zetaLocalErrorBudgetSharp t := by
  have h := mul_le_mul_of_nonneg_left (adaptiveEnvelope_double_le t)
    zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  nlinarith

theorem zetaLocalErrorBudgetSharp_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaLocalErrorBudgetSharp u ≤ 2 * zetaLocalErrorBudgetSharp t := by
  have h := mul_le_mul_of_nonneg_left (adaptiveEnvelope_nearby hut)
    zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  nlinarith

theorem zetaLocalErrorBudgetSharp_mono_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaLocalErrorBudgetSharp u ≤ zetaLocalErrorBudgetSharp t := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (adaptiveEnvelope_mono_abs hut)
    zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaNegativeLogDerivative_re_budget_sharp {σ : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re + zetaLocalErrorBudgetSharp t := by
  let s : ℂ := (σ:ℂ)+Complex.I*t
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hs : 1 < s.re := by simpa [s] using hσ
  have hp : s ≠ 1 := by intro h; simpa [h] using hs
  have hz := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm (zetaLocalAnalyticRemainder c s)).trans
    (zetaLocalAnalyticRemainder_log_bound_sharp t hz)
  have hsum : 0 ≤ (∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(s-a)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun a ha => zetaLocalZeroTerm_re_nonneg hs ha)
  change (zetaNegativeLogDerivative s).re ≤ _
  rw [he, Complex.add_re, Complex.sub_re]
  unfold zetaLocalErrorBudgetSharp
  linarith

theorem zetaNegativeLogDerivative_re_budget_of_zero_sharp {σ β t : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) + zetaLocalErrorBudgetSharp t := by
  have hs : 1 < ((σ:ℂ)+Complex.I*t).re := by simpa using hσ
  have hp : (σ:ℂ)+Complex.I*t ≠ 1 := by intro h; simpa [h] using hs
  have hmem := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hmem) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm _).trans (zetaLocalAnalyticRemainder_log_bound_sharp t hmem)
  have hsum := zetaLocalZeroSum_re_lower hσ hβ ha hz
  rw [he, Complex.add_re, Complex.sub_re]
  unfold zetaLocalErrorBudgetSharp
  linarith

theorem zetaZeroFreeWidthSharp_pos (t : ℝ) : 0 < zetaZeroFreeWidthSharp t := by
  have h : 0 < zetaLocalErrorBudgetSharp t :=
    lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudgetSharp_ge_one t)
  unfold zetaZeroFreeWidthSharp
  positivity

theorem zetaZeroFreeWidthSharp_le (t : ℝ) : zetaZeroFreeWidthSharp t ≤ 1/1000 := by
  have h := zetaLocalErrorBudgetSharp_ge_one t
  unfold zetaZeroFreeWidthSharp
  apply (div_le_iff₀ (by linarith : 0 < 1000 * zetaLocalErrorBudgetSharp t)).mpr
  linarith

theorem zeta_ne_zero_explicit_strip_sharp {s : ℂ} (hs : s ≠ 1)
    (hstrip : 1 - zetaZeroFreeWidthSharp s.im ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hr : 1 < s.re
  · exact riemannZeta_ne_zero_of_one_lt_re hr
  have hre : s.re ≤ 1 := le_of_not_gt hr
  by_cases ht : (1/8:ℝ) ≤ |s.im|
  · have he : (s.re:ℂ)+Complex.I*s.im = s := by apply Complex.ext <;> simp
    have hw := zetaZeroFreeWidthSharp_le s.im
    have hβ34 : (3/4:ℝ) ≤ s.re := by linarith
    have hA1 := zetaLocalErrorBudgetSharp_ge_one s.im
    have hscale : 1 / (100 * zetaLocalErrorBudgetSharp s.im) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hb0 (σ : ℝ) (hσ : 1 < σ) (hσ2 : σ ≤ 1 + (1:ℝ)) :
        (zetaNegativeLogDerivative (σ:ℂ)).re ≤ 1/(σ-1) + zetaLocalErrorBudgetSharp 0 := by
      have hb := zetaNegativeLogDerivative_re_budget_sharp hσ (by norm_num at hσ2; exact hσ2) 0
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hb
      have hp0 : (1/(((σ:ℝ):ℂ)-1)).re = 1/(σ-1) := by
        rw [show ((σ:ℝ):ℂ)-1 = ((σ-1:ℝ):ℂ) by push_cast; ring]
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      rwa [hp0] at hb
    have hb2 (σ : ℝ) (hσ : 1 < σ) (hσ2 : σ ≤ 1 + (1:ℝ)) :
        (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*(2*s.im))).re ≤
          (1/(((σ:ℂ)+Complex.I*(2*s.im))-1)).re + zetaLocalErrorBudgetSharp (2*s.im) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        (zetaNegativeLogDerivative_re_budget_sharp hσ (by norm_num at hσ2; exact hσ2) (2*s.im))
    have hb1 (σ : ℝ) (hσ : 1 < σ) (hσ2 : σ ≤ 1 + (1:ℝ))
        (hz : riemannZeta ((s.re:ℂ)+Complex.I*s.im) = 0) :
        (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*s.im)).re ≤
          (1/(((σ:ℂ)+Complex.I*s.im)-1)).re - 1/(σ-s.re) + zetaLocalErrorBudgetSharp s.im := by
      exact zetaNegativeLogDerivative_re_budget_of_zero_sharp hσ
        (by norm_num at hσ2; exact hσ2) hβ34 (by rwa [he]) hz
    have h := zeta_ne_zero_subconvex_transfer (Φ := zetaLocalErrorBudgetSharp) (η := 1)
      (β := s.re) (t := s.im) zero_lt_one le_rfl hA1
      (zetaLocalErrorBudgetSharp_zero_le s.im) (zetaLocalErrorBudgetSharp_double_le s.im)
      hscale hb0 hb2 hb1 ht (by simpa only [zetaZeroFreeWidthSharp] using hstrip)
      (by simpa only [he] using hs)
    simpa only [he] using h
  · apply zeta_ne_zero_near_one _ hs
    have h := Complex.norm_le_abs_re_add_abs_im (s-1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero, abs_of_nonpos (sub_nonpos.mpr hre)] at h
    have hw := zetaZeroFreeWidthSharp_le s.im
    change ‖s-1‖ ≤ _ at h
    linarith

end
end JacobsthalFormal.V6Transfer.EnvelopeTransfer
