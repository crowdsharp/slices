import V6AdaptiveEnvelope
import V5MoebiusPerron
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal.V6Transfer
open JacobsthalLean Set Metric Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section

def cAdaptive : ℝ := 1+zetaLocalRemainderCoefficientSharp*bAdaptive
def dAdaptive : ℝ := (4000*cAdaptive+4)*bAdaptive/Real.log (6/5:ℝ)+160*bAdaptive
def eAdaptive : ℝ := 2*(4000*cAdaptive+dAdaptive)+2*Real.exp 1*(1+dAdaptive)/Real.pi+6*Real.exp 1/Real.pi
def aAdaptive : ℝ := (1+Real.log 4)^2*eAdaptive*(Nat.factorial 16:ℝ)*(4000*cAdaptive)^16
def CAdaptive : ℝ := 5*Real.sqrt aAdaptive+9*aAdaptive+1280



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
  have hk := kSharpIv_sound.2
  norm_num [Encloses,kSharpIv,ivScale] at hk
  have hb := bAdaptive_upper_precise
  have hb0 := bAdaptive_pos.le
  calc
    cAdaptive ≤ 1+(46856018684683846732/10^18:ℝ)*(7/5:ℝ) := by
      unfold cAdaptive
      gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem dAdaptive_pos : 0 < dAdaptive := by
  have := bAdaptive_pos
  have := cAdaptive_pos
  have : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold dAdaptive
  positivity

theorem dAdaptive_upper_precise : dAdaptive ≤ (2080000:ℝ) := by
  have hc := cAdaptive_upper_precise
  have hb := bAdaptive_upper_precise
  have hb0 := bAdaptive_pos.le
  have hc0 := cAdaptive_pos.le
  have hl := sharpLogSixFifths_sound.1
  norm_num [Encloses,sharpLogSixFifths,ivScale] at hl
  calc
    dAdaptive ≤ (4000*(67:ℝ)+4)*(7/5:ℝ)/
      (182321556793954618/10^18:ℝ)+160*(7/5:ℝ) := by
        unfold dAdaptive
        gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem eAdaptive_pos : 0 < eAdaptive := by
  have := cAdaptive_pos
  have := dAdaptive_pos
  have := Real.pi_pos
  unfold eAdaptive
  positivity

theorem eAdaptive_upper_precise : eAdaptive ≤ (8300000:ℝ) := by
  have hc := cAdaptive_upper_precise
  have hd := dAdaptive_upper_precise
  have hc0 := cAdaptive_pos.le
  have hd0 := dAdaptive_pos.le
  have he := exp1CertIv_sound.2
  have hp := piCertIv_sound.1
  norm_num [Encloses,exp1CertIv,piCertIv,ivScale] at he hp
  calc
    eAdaptive ≤ 2*(4000*(67:ℝ)+(2080000:ℝ))+
      2*(2718281828459131679/10^18:ℝ)*(1+(2080000:ℝ))/(3141592653589793238/10^18:ℝ)+
      6*(2718281828459131679/10^18:ℝ)/(3141592653589793238/10^18:ℝ) := by
        unfold eAdaptive
        gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num

theorem aAdaptive_upper_precise : aAdaptive ≤ (71/10:ℝ)*(10:ℝ)^107 := by
  have hc := cAdaptive_upper_precise
  have he := eAdaptive_upper_precise
  have hc0 := cAdaptive_pos.le
  have he0 := eAdaptive_pos.le
  have hlog2 := sharpLogTwo_sound.2
  norm_num [Encloses,sharpLogTwo,sharpLogEightFifths,sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths,NIV.add,ivScale] at hlog2
  have hlog4 : Real.log 4 ≤ (1386294361119890698/10^18:ℝ) := by
    have h : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
    rw [h]
    linarith
  have hlog0 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  calc
    aAdaptive ≤ (1+(1386294361119890698/10^18:ℝ))^2*(8300000:ℝ)*
        (Nat.factorial 16:ℝ)*(4000*(67:ℝ))^16 := by
      unfold aAdaptive
      gcongr <;> norm_num at * <;> linarith
    _ ≤ _ := by norm_num [Nat.factorial]

theorem CAdaptive_upper : CAdaptive ≤ (64/10:ℝ)*(10:ℝ)^108 := by
  have ha := aAdaptive_upper_precise
  have hs : Real.sqrt aAdaptive ≤ (9:ℝ)*10^53 := by
    have ha' : aAdaptive ≤ ((9:ℝ)*10^53)^2 := ha.trans (by norm_num)
    have h := Real.sqrt_le_sqrt ha'
    rwa [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)] at h
  unfold CAdaptive
  linarith


theorem aAdaptive_pos : 0 < aAdaptive := by
  have hc := cAdaptive_pos
  have he := eAdaptive_pos
  have hl : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have hf : 0 < (Nat.factorial 16:ℝ) := by exact_mod_cast Nat.factorial_pos 16
  unfold aAdaptive
  positivity

theorem CAdaptive_pos : 0 < CAdaptive := by
  have ha := aAdaptive_pos
  unfold CAdaptive
  positivity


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

theorem zetaReflectedFunction_logDerivative_bound_extended_sharp_adaptive (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/8)) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      160 * adaptiveEnvelope t := by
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
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (9/8:ℝ) < 5/4)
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

theorem CAdaptive_ge_1280 : (1280:ℝ) ≤ CAdaptive := by
  have ha := aAdaptive_pos
  have hs := Real.sqrt_nonneg aAdaptive
  unfold CAdaptive
  linarith

theorem primeTheta_log_cube_CAdaptive_small {x : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hx4 : x ≤ Real.exp 4) :
    |primeThetaSummatory x/x-1| ≤ CAdaptive/(Real.log (x/2))^3 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : Real.log x ≤ 4 := by simpa using Real.log_le_log hx0 hx4
  have hL : 1 ≤ Real.log (x/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x/2 by linarith)
  have hL4 : Real.log (x/2) ≤ 4 := (Real.log_le_log (by positivity) (by linarith : x/2≤x)).trans hlx
  obtain ⟨hn,hu⟩ := primeThetaSummatory_nonneg_and_le hx1
  have hnorm0 : 0 ≤ primeThetaSummatory x/x := div_nonneg hn hx0.le
  have hnorm4 : primeThetaSummatory x/x ≤ 4 := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlx hx0.le]
  have hb : |primeThetaSummatory x/x-1| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := pow_le_pow_left₀ (show 0≤Real.log (x/2) by linarith) hL4 3
  have hC := CAdaptive_ge_1280
  apply hb.trans
  apply (le_div_iff₀ (by positivity : 0 < (Real.log (x/2))^3)).mpr
  norm_num at hp
  linarith

theorem weighted_CAdaptive_of_large_theta (hBig : ∀ x : ℝ, Real.exp 4 ≤ x →
      |primeThetaSummatory x/x-1| ≤ CAdaptive/(Real.log (x/2))^3)
    {a : ℝ} (ha : 2 * Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a - mertensWeightedConstant| ≤
      6 * CAdaptive / (Real.log a)^2 := by
  have hTheta {x : ℝ} (hx : 2*Real.exp 1≤x) :
      |primeThetaSummatory x/x-1| ≤ CAdaptive/(Real.log (x/2))^3 := by
    by_cases hh : x≤Real.exp 4
    · exact primeTheta_log_cube_CAdaptive_small hx hh
    · exact hBig x (le_of_not_ge hh)
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have ha2 : 2 < a := by linarith
  have htail_abs : |∫ t in Ioi a, primeThetaWeightedError t| ≤
      CAdaptive / (2 * (Real.log (a/2))^2) := by
    have hnorm := norm_integral_le_integral_norm
      (f := primeThetaWeightedError) (μ := volume.restrict (Ioi a))
    simp only [Real.norm_eq_abs] at hnorm
    have hmono := integral_mono_ae (primeThetaWeightedError_integrable ha).abs
      ((primeThetaLogCubicKernel_integrable ha2).const_mul CAdaptive)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_ge : 2 * Real.exp 1 ≤ t := ha.trans ht.le
        have ht0 : 0 < t := by linarith
        rw [show primeThetaWeightedError t = (primeThetaSummatory t / t - 1) / t by
          unfold primeThetaWeightedError; field_simp [ht0.ne', pow_two],
          abs_div, abs_of_pos ht0]
        exact (div_le_div_of_nonneg_right (hTheta ht_ge) ht0.le).trans_eq
          (by unfold primeThetaLogCubicKernel<;> ring))
    rw [MeasureTheory.integral_const_mul, primeThetaLogCubicKernel_integral ha2] at hmono
    exact hnorm.trans (by simpa only [mul_one_div] using hmono)
  have hsum_err : |mertensWeightedRemainder a - mertensWeightedConstant| ≤
      CAdaptive / (Real.log (a/2))^3 +
        CAdaptive / (2 * (Real.log (a/2))^2) := by
    rw [mertensWeightedRemainder_series_tail_identity ha]
    exact (abs_sub _ _).trans (add_le_add (hTheta ha) htail_abs)
  have hL : 1 ≤ Real.log (a/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ a/2 by linarith)
  have hLp : 0 < Real.log (a/2) := by linarith
  have hlp : 0 < Real.log a := Real.log_pos ha1
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : Real.log a ≤ 2 * Real.log (a/2) := by
    rw [show Real.log a = Real.log (a/2) + Real.log 2 by rw [Real.log_div ha0.ne' (by norm_num)]<;> ring]
    linarith
  have hs : (Real.log a)^2 ≤ 4 * (Real.log (a/2))^2 := by
    nlinarith [mul_self_le_mul_self hlp.le hl]
  have hpow : (Real.log (a/2))^2 ≤ (Real.log (a/2))^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log (a/2)))]
  have hb := div_le_div_of_nonneg_left CAdaptive_pos.le (pow_pos hLp 2) hpow
  calc
    _ ≤ CAdaptive / (Real.log (a/2))^3 +
        CAdaptive / (2 * (Real.log (a/2))^2) := hsum_err
    _ ≤ 3 * CAdaptive / (2 * (Real.log (a/2))^2) :=
      (add_le_add hb le_rfl).trans_eq (by ring)
    _ ≤ 6 * CAdaptive / (Real.log a)^2 := by
      apply (div_le_div_iff₀ (by positivity) (pow_pos hlp 2)).mpr
      have hm := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 3 * CAdaptive from
          mul_nonneg (by norm_num) CAdaptive_pos.le)
      nlinarith only [hm]

/-- Explicit specialization point: the new weighted remainder estimate is still required. -/
theorem harmonic_CAdaptive_of_weighted_square {a : ℝ} (ha : 2*Real.exp 1 ≤ a)
    (hR : ∀ t : ℝ, a ≤ t →
      |mertensWeightedRemainder t-mertensWeightedConstant| ≤ 6*CAdaptive/(Real.log t)^2) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*CAdaptive/(Real.log a)^3 := by
  exact V5Transfer.harmonic_cube_of_weighted_square ha CAdaptive_pos.le hR


end
end JacobsthalFormal.V6Transfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

theorem zetaZero_re_lt_strip_boundary_sharp {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s = 0) :
    s.re < 1 - zetaZeroFreeWidthSharp s.im :=
  lt_of_not_ge (fun h => zeta_ne_zero_explicit_strip_sharp hs h hz)

theorem zetaPoleRemoved_ne_zero_explicit_strip_sharp {s : ℂ}
    (hstrip : 1 - zetaZeroFreeWidthSharp s.im ≤ s.re) : zetaPoleRemoved s ≠ 0 := by
  intro h
  have hz := (zetaPoleRemoved_zero_iff s).mp h
  exact zeta_ne_zero_explicit_strip_sharp hz.1 hstrip hz.2

def zetaContourBoundSharp (t : ℝ) : ℝ :=
  (4000 * zetaLocalErrorBudgetSharp t + 4) *
    (adaptiveEnvelope (t) / Real.log (6/5)) +
    160 * adaptiveEnvelope (t)

theorem zetaPoleRemoved_logDerivative_contour_bound_sharp {s : ℂ}
    (hs : 1 - zetaZeroFreeWidthSharp s.im / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ ≤ zetaContourBoundSharp s.im := by
  let c : ℂ := (2:ℂ)+Complex.I*s.im
  let N : ℝ := zetaDiskZeroCount c (5/4)
  let L : ℝ := adaptiveEnvelope (s.im)
  have hw_le := zetaZeroFreeWidthSharp_le s.im
  have hw_pos := zetaZeroFreeWidthSharp_pos s.im
  have hmem : s ∈ closedBall c (9/8) := by
    have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [mem_closedBall_iff_norm, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  have hinner : s ∈ closedBall c (5/4) := closedBall_subset_closedBall (by norm_num) hmem
  have houter : ‖s - c‖ ≤ 3/2 := (mem_closedBall_iff_norm.mp hmem).trans (by norm_num)
  have hnon := zetaPoleRemoved_ne_zero_explicit_strip_sharp (by linarith)
  have he := zetaPoleRemoved_local_logDerivative hinner hnon
  have hzero : ‖∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(s-a)‖ ≤
      (4000 * zetaLocalErrorBudgetSharp s.im) * N := by
    have hrec : ∀ a ∈ zetaDiskZeros c (5/4),
        ‖1/(s-a)‖ ≤ 4000 * zetaLocalErrorBudgetSharp s.im := by
      intro a ha
      have hma := (mem_zetaDiskZeros c a (5/4)).mp ha
      have him : |a.im - s.im| ≤ 2 := by
        have h := (Complex.abs_im_le_norm (a - c)).trans (mem_closedBall_iff_norm.mp hma.1)
        simp only [c, Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, zero_add] at h
        linarith
      have hbud := zetaLocalErrorBudgetSharp_nearby him
      have hAu : 0 < zetaLocalErrorBudgetSharp a.im :=
        lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudgetSharp_ge_one a.im)
      have hAs : 0 < zetaLocalErrorBudgetSharp s.im :=
        lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudgetSharp_ge_one s.im)
      have hw_near : zetaZeroFreeWidthSharp s.im / 2 ≤ zetaZeroFreeWidthSharp a.im := by
        unfold zetaZeroFreeWidthSharp
        rw [show (1/(1000*zetaLocalErrorBudgetSharp s.im))/2 =
          1/(2000*zetaLocalErrorBudgetSharp s.im) by ring]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hza := zetaZero_re_lt_strip_boundary_sharp hma.2.1 hma.2.2
      have hre_le : s.re - a.re ≤ ‖s - a‖ := by
        simpa only [Complex.sub_re] using Complex.re_le_norm (s - a)
      have hsep : zetaZeroFreeWidthSharp s.im / 4 ≤ ‖s - a‖ := by linarith
      rw [norm_div, norm_one]
      refine (one_div_le_one_div_of_le (by positivity) hsep).trans_eq ?_
      unfold zetaZeroFreeWidthSharp
      field_simp [hAs.ne']
      ring
    calc
      _ ≤ ∑ a ∈ zetaDiskZeros c (5/4), ‖(zetaZeroMultiplicity a:ℂ)/(s-a)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ zetaDiskZeros c (5/4),
          (zetaZeroMultiplicity a:ℝ)*(4000*zetaLocalErrorBudgetSharp s.im) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [show (zetaZeroMultiplicity a:ℂ)/(s-a) =
          (zetaZeroMultiplicity a:ℂ)*(1/(s-a)) by ring, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hrec a ha) (Nat.cast_nonneg _)
      _ = _ := by
        dsimp only [N, zetaDiskZeroCount]
        rw [← Finset.sum_mul, Nat.cast_sum, mul_comm]
  have hH := (zetaReflectedFunction_logDerivative_bound_extended_sharp_adaptive s.im hmem).trans
    (mul_le_mul_of_nonneg_left (adaptiveEnvelope_le_self s.im) (by norm_num : (0:ℝ)≤160))
  have hC := reflectedZeroCorrection_outer_bound (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1) houter
  have hcount : N ≤ L / Real.log (6/5) := (zetaDiskZeroCount_le_adaptive s.im).trans
    (div_le_div_of_nonneg_right (adaptiveEnvelope_le_self s.im) (Real.log_pos (by norm_num : (1:ℝ)<6/5)).le)
  have hA : 0 < zetaLocalErrorBudgetSharp s.im :=
    lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudgetSharp_ge_one s.im)
  rw [he]
  have htriangle := (norm_add_le
    ((∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(s-a)) +
      deriv (zetaReflectedFunction c) s / zetaReflectedFunction c s)
    (reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c s)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hcount' := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ 4000 * zetaLocalErrorBudgetSharp s.im + 4 by positivity)
  change _ ≤ (4000*zetaLocalErrorBudgetSharp s.im+4)*(L/Real.log (6/5))+160*L
  change _ ≤ 160*L at hH
  change _ ≤ 4*N at hC
  linarith

theorem zetaNegativeLogDerivative_contour_bound_sharp {s : ℂ} (hne : s ≠ 1)
    (hs : 1 - zetaZeroFreeWidthSharp s.im / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖zetaNegativeLogDerivative s‖ ≤ 1/‖s-1‖ + zetaContourBoundSharp s.im := by
  have hn := zeta_ne_zero_explicit_strip_sharp hne
    (by have := zetaZeroFreeWidthSharp_pos s.im; linarith)
  have he : zetaNegativeLogDerivative s =
      1/(s-1) - deriv zetaPoleRemoved s / zetaPoleRemoved s := by
    rw [zetaPoleRemoved_logDerivative hne hn]
    unfold zetaNegativeLogDerivative
    ring
  rw [he]
  have h := (norm_sub_le (1/(s-1)) (deriv zetaPoleRemoved s / zetaPoleRemoved s)).trans
    (add_le_add le_rfl (zetaPoleRemoved_logDerivative_contour_bound_sharp hs hs2))
  simpa only [norm_div, norm_one] using h


end
end JacobsthalFormal.V6Transfer.EnvelopeTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V6Transfer.EnvelopeTransfer
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
noncomputable section
def zetaContourLeftSharp (T : ℝ) : ℝ := 1 - zetaZeroFreeWidthSharp T / 4

def zetaContourRectangleSharp (σ T : ℝ) : Set ℂ :=
  Icc (zetaContourLeftSharp T) σ ×ℂ Icc (-T) T

def zetaContourLinearConstantSharp : ℝ :=
  1 + zetaLocalRemainderCoefficientSharp * bAdaptive

def zetaContourQuadraticConstantSharp : ℝ :=
  (4000 * zetaContourLinearConstantSharp + 4) * bAdaptive / Real.log (6/5) +
    160 * bAdaptive

def smoothedMangoldtDecayCoefficientSharp : ℝ :=
  2 * (4000 * zetaContourLinearConstantSharp + zetaContourQuadraticConstantSharp) +
    2 * Real.exp 1 * (1 + zetaContourQuadraticConstantSharp) / Real.pi +
    6 * Real.exp 1 / Real.pi

def smoothedMangoldtDecayBoundSharp (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficientSharp * (Real.log x)^2 *
    Real.exp (-Real.sqrt (Real.log x) / (4000 * zetaContourLinearConstantSharp))

def mangoldtLocalEnvelopeSharp (x : ℝ) : ℝ :=
  smoothedMangoldtDecayCoefficientSharp * (Real.log (2*x))^2 *
    Real.exp (-Real.sqrt (Real.log (x/2)) / (4000 * zetaContourLinearConstantSharp))

def mangoldtExplicitErrorSharp (x : ℝ) : ℝ :=
  5 * Real.sqrt (mangoldtLocalEnvelopeSharp x) + 9 * mangoldtLocalEnvelopeSharp x

def mangoldtLogDecayConstantSharp : ℝ :=
  (1 + Real.log 4)^2 * smoothedMangoldtDecayCoefficientSharp *
    (Nat.factorial 16 : ℝ) * (4000 * zetaContourLinearConstantSharp)^16

def primeThetaLogDecayConstantSharp : ℝ :=
  5 * Real.sqrt mangoldtLogDecayConstantSharp + 9 * mangoldtLogDecayConstantSharp + 1280

theorem zetaContourLinearConstantSharp_ge_one : 1 ≤ zetaContourLinearConstantSharp := by
  have := mul_nonneg zetaLocalRemainderCoefficientSharp_pos.le bAdaptive_pos.le
  unfold zetaContourLinearConstantSharp
  linarith

theorem zetaContourQuadraticConstantSharp_pos : 0 < zetaContourQuadraticConstantSharp := by
  have := zetaContourLinearConstantSharp_ge_one
  have := bAdaptive_pos
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourQuadraticConstantSharp
  positivity

theorem smoothedMangoldtDecayCoefficientSharp_pos : 0 < smoothedMangoldtDecayCoefficientSharp := by
  have := zetaContourLinearConstantSharp_ge_one
  have := zetaContourQuadraticConstantSharp_pos
  unfold smoothedMangoldtDecayCoefficientSharp
  positivity

theorem mangoldtLogDecayConstantSharp_pos : 0 < mangoldtLogDecayConstantSharp := by
  have := smoothedMangoldtDecayCoefficientSharp_pos
  have := zetaContourLinearConstantSharp_ge_one
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold mangoldtLogDecayConstantSharp
  positivity

theorem primeThetaLogDecayConstantSharp_pos : 0 < primeThetaLogDecayConstantSharp := by
  have := mangoldtLogDecayConstantSharp_pos
  unfold primeThetaLogDecayConstantSharp
  positivity

theorem zetaZeroFreeWidthSharp_antitone_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaZeroFreeWidthSharp t ≤ zetaZeroFreeWidthSharp u := by
  unfold zetaZeroFreeWidthSharp
  exact div_le_div_of_nonneg_left (by norm_num)
    (by have := zetaLocalErrorBudgetSharp_ge_one u; linarith)
    (mul_le_mul_of_nonneg_left (zetaLocalErrorBudgetSharp_mono_abs hut) (by norm_num))

theorem zetaContourLeftSharp_half_lt_one (T : ℝ) :
    1/2 ≤ zetaContourLeftSharp T ∧ zetaContourLeftSharp T < 1 := by
  have hle := zetaZeroFreeWidthSharp_le T
  have hpos := zetaZeroFreeWidthSharp_pos T
  unfold zetaContourLeftSharp
  exact ⟨by linarith, by linarith⟩

theorem zetaContourBoundSharp_nonneg (t : ℝ) : 0 ≤ zetaContourBoundSharp t := by
  have hA := zetaLocalErrorBudgetSharp_ge_one t
  have hL : 0 ≤ adaptiveEnvelope (t) := (adaptiveEnvelope_pos t).le
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaContourBoundSharp
  positivity

theorem zetaContourBoundSharp_mono_abs {u t : ℝ} (h : |u| ≤ |t|) :
    zetaContourBoundSharp u ≤ zetaContourBoundSharp t := by
  have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  have hLu : 0 ≤ adaptiveEnvelope (u) := (adaptiveEnvelope_pos u).le
  have hL : adaptiveEnvelope (u) ≤ adaptiveEnvelope (t) := adaptiveEnvelope_mono_abs h
  have hA := zetaLocalErrorBudgetSharp_mono_abs h
  unfold zetaContourBoundSharp
  exact add_le_add (mul_le_mul (by linarith) (div_le_div_of_nonneg_right hL hd.le)
    (div_nonneg hLu hd.le) (by have := zetaLocalErrorBudgetSharp_ge_one t; linarith))
    (mul_le_mul_of_nonneg_left hL (by norm_num))

/-- Parametric rectangle shift on any zero-free abscissa a in [1/2, 1). -/
theorem smoothedMangoldtSum_parametric_shift {x a σ T : ℝ}
    (hx : 0 < x) (ha_half : 1/2 ≤ a) (ha1 : a < 1) (hσ : 1 < σ) (hT : 0 < T)
    (hnon : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, zetaPoleRemoved s ≠ 0) :
    ‖(smoothedMangoldtSum x : ℂ) - (x : ℂ)/2‖ ≤
      ‖zetaSmoothedPerronTruncated a x T‖ +
      ‖Complex.I / (2*(Real.pi:ℂ)) *
        ((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in a..σ, zetaPerronFunction x (perronVertical r T))‖ +
      (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  have hab : a ≤ σ := ha1.le.trans hσ.le
  have hTT : -T ≤ T := by linarith
  have hpos_re : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, 0 < s.re :=
    fun s hs => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ha_half.trans hs.1.1)
  have hd_rect : DifferentiableOn ℂ (zetaPerronPoleRemoved x) ([[a, σ]] ×ℂ [[-T, T]]) := by
    rw [uIcc_of_le hab, uIcc_of_le hTT]
    intro s hs
    exact (zetaPerronPoleRemoved_differentiableAt x (hpos_re s hs) (hnon s hs)).differentiableWithinAt
  have hrect0 : perronRectangleBoundary (zetaPerronPoleRemoved x) a σ T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (zetaPerronPoleRemoved x) (perronVertical a (-T)) (perronVertical σ T)
      (by simpa only [perronVertical_re, perronVertical_im] using hd_rect)
    simp only [perronVertical_re, perronVertical_im, smul_eq_mul] at h
    simpa only [perronRectangleBoundary, perronVertical] using h
  have hmem (r t : ℝ) (hr : r ∈ Icc a σ) (ht : t ∈ Icc (-T) T) :
      perronVertical r t ∈ Icc a σ ×ℂ Icc (-T) T :=
    ⟨by simpa only [Set.mem_preimage, perronVertical_re] using hr,
      by simpa only [Set.mem_preimage, perronVertical_im] using ht⟩
  have hcorr : perronRectangleBoundary
      (fun s => zetaPerronFunction x s - ((x:ℂ)/2)/(s-1)) a σ T = 0 := by
    have he : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, s ≠ 1 →
        zetaPerronFunction x s - ((x:ℂ)/2)/(s-1) = zetaPerronPoleRemoved x s := by
      intro s hs hn
      rw [zetaPerronFunction_pole_decomposition hx hn (hnon s hs)]
      ring
    have hhor : ∀ t ∈ ({-T, T} : Set ℝ),
        (∫ r in a..σ, zetaPerronFunction x (perronVertical r t) - ((x:ℂ)/2)/(perronVertical r t - 1)) =
        ∫ r in a..σ, zetaPerronPoleRemoved x (perronVertical r t) := by
      intro t hmt
      have htt : t ∈ Icc (-T) T := by rcases hmt with h|h <;> simp_all [Set.mem_singleton_iff]
      have htn : t ≠ 0 := by rcases hmt with h|h <;> simp_all [Set.mem_singleton_iff, hT.ne']
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab] at hr
      apply he _ (hmem r t hr htt)
      intro h; exact htn (by simpa using congrArg Complex.im h)
    have hver : ∀ r ∈ ({a, σ} : Set ℝ),
        (∫ t in -T..T, zetaPerronFunction x (perronVertical r t) - ((x:ℂ)/2)/(perronVertical r t - 1)) =
        ∫ t in -T..T, zetaPerronPoleRemoved x (perronVertical r t) := by
      intro r hmr
      have hrr : r ∈ Icc a σ := by rcases hmr with h|h <;> simp_all [Set.mem_singleton_iff]
      have hrn : r ≠ 1 := by
        rcases hmr with h|h
        · exact h ▸ ha1.ne
        · exact (Set.mem_singleton_iff.mp h) ▸ hσ.ne'
      apply intervalIntegral.integral_congr
      intro t htm
      rw [uIcc_of_le hTT] at htm
      apply he _ (hmem r t hrr htm)
      intro h; exact hrn (by simpa using congrArg Complex.re h)
    unfold perronRectangleBoundary
    rw [hhor (-T) (by simp), hhor T (by simp), hver σ (by simp), hver a (by simp)]
    exact hrect0
  have hf_int : PerronRectangleIntegrable (zetaPerronFunction x) a σ T := by
    have hhor_i (t : ℝ) (ht : t = -T ∨ t = T) :
        IntervalIntegrable (fun r => zetaPerronFunction x (perronVertical r t)) volume a σ := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply continuousOn_of_forall_continuousAt
      intro r hr
      have htt : t ∈ Icc (-T) T := by rcases ht with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
      have hne : perronVertical r t ≠ 1 := by
        intro he; have hi : t = 0 := by simpa using congrArg Complex.im he
        rcases ht with h|h <;> linarith
      have hc : Continuous (fun u : ℝ => perronVertical u t) :=
        Complex.continuous_ofReal.add continuous_const
      exact (zetaPerronFunction_continuousAt hx (hpos_re _ (hmem r t hr htt)) hne
        (hnon _ (hmem r t hr htt))).comp (f := fun u : ℝ => perronVertical u t) hc.continuousAt
    have hver_i (r : ℝ) (hr : r = a ∨ r = σ) :
        IntervalIntegrable (fun t => zetaPerronFunction x (perronVertical r t)) volume (-T) T := by
      apply ContinuousOn.intervalIntegrable_of_Icc hTT
      apply continuousOn_of_forall_continuousAt
      intro t ht
      have hrr : r ∈ Icc a σ := by rcases hr with rfl|rfl <;> exact ⟨by linarith, by linarith⟩
      have hne : perronVertical r t ≠ 1 := by
        intro he; have hi : r = 1 := by simpa using congrArg Complex.re he
        rcases hr with h|h <;> linarith
      exact (zetaPerronFunction_continuousAt hx (hpos_re _ (hmem r t hrr ht)) hne
        (hnon _ (hmem r t hrr ht))).comp (perronVertical_continuous r).continuousAt
    exact ⟨hhor_i _ (.inl rfl), hhor_i _ (.inr rfl), hver_i _ (.inr rfl), hver_i _ (.inl rfl)⟩
  have hp_int : PerronRectangleIntegrable (fun s => ((x:ℂ)/2)/(s-1)) a σ T := by
    simpa only [mul_one_div] using (rectanglePole_integrable ha1 hσ hT).const_mul ((x:ℂ)/2)
  rw [perronRectangleBoundary_sub hf_int hp_int, sub_eq_zero] at hcorr
  have hpole_val : perronRectangleBoundary (fun s => ((x:ℂ)/2)/(s-1)) a σ T =
      2*(Real.pi:ℂ)*Complex.I*((x:ℂ)/2) := by
    rw [show (fun s : ℂ => ((x:ℂ)/2)/(s-1)) = (fun s => ((x:ℂ)/2)*(1/(s-1))) by funext s<;> ring,
      perronRectangleBoundary_const_mul, rectanglePole_boundary_integral ha1 hσ hT]
    ring
  rw [hpole_val] at hcorr
  have hvshift : (∫ t in -T..T, zetaPerronFunction x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronFunction x (perronVertical a t)) +
        2*(Real.pi:ℂ)*((x:ℂ)/2) +
        Complex.I*((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in a..σ, zetaPerronFunction x (perronVertical r T)) := by
    unfold perronRectangleBoundary at hcorr
    apply mul_left_cancel₀ Complex.I_ne_zero
    simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    linear_combination hcorr
  let H : ℂ := Complex.I / (2*(Real.pi:ℂ)) *
    ((∫ r in a..σ, zetaPerronFunction x (perronVertical r (-T))) -
      ∫ r in a..σ, zetaPerronFunction x (perronVertical r T))
  have htrunc_shift : zetaSmoothedPerronTruncated σ x T =
      (x:ℂ)/2 + zetaSmoothedPerronTruncated a x T + H := by
    unfold zetaSmoothedPerronTruncated
    simp_rw [← zetaPerronFunction_vertical]
    rw [hvshift]
    dsimp [H]
    have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have happ := smoothedMangoldtSum_perron_approximation hσ hx hT
  rw [htrunc_shift] at happ
  let Sx : ℂ := (smoothedMangoldtSum x : ℂ)
  let L : ℂ := zetaSmoothedPerronTruncated a x T
  have he : Sx - (x:ℂ)/2 = (Sx - ((x:ℂ)/2 + L + H)) + (L + H) := by ring
  rw [he]
  have h1 := norm_add_le (Sx - ((x:ℂ)/2 + L + H)) (L + H)
  have h2 := norm_add_le L H
  change ‖Sx - ((x:ℂ)/2 + L + H)‖ ≤ _ at happ
  linarith


end
end JacobsthalFormal.V6Transfer.EnvelopeTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V6Transfer.EnvelopeTransfer
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
noncomputable section
/-- Sharpened smoothed von Mangoldt decay bound for x >= e. -/
theorem smoothedMangoldtSum_decay_bound_sharp {x : ℝ} (hx4 : Real.exp 4 ≤ x) :
    |smoothedMangoldtSum x / x - 1/2| ≤ smoothedMangoldtDecayBoundSharp x := by
  have hx : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤4)).trans hx4
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hx
  let T : ℝ := smoothedMangoldtContourHeight x
  have hT : 0 < T := smoothedMangoldtContourHeight_pos x
  let σ : ℝ := smoothedPerronAbscissa x
  have hs := smoothedPerronAbscissa_range hx
  have ha := zetaContourLeftSharp_half_lt_one T
  have hnon : ∀ s ∈ zetaContourRectangleSharp σ T, zetaPoleRemoved s ≠ 0 := by
    intro s hmem
    have ht : |s.im| ≤ |T| := (abs_le.mpr hmem.2).trans (le_abs_self T)
    have hw := zetaZeroFreeWidthSharp_antitone_abs ht
    have hr : 1 - zetaZeroFreeWidthSharp T / 4 ≤ s.re := hmem.1.1
    have hw_pos := zetaZeroFreeWidthSharp_pos s.im
    exact zetaPoleRemoved_ne_zero_explicit_strip_sharp (by linarith)
  have hshift := smoothedMangoldtSum_parametric_shift hx0 ha.1 ha.2 hs.1 hT hnon
  have hleft_maj : ∀ t ∈ Icc (-T) T,
      ‖zetaPerronFunction x (perronVertical (zetaContourLeftSharp T) t)‖ ≤
        (4 * x^(zetaContourLeftSharp T) *
          (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T)) * (1 + t^2)⁻¹ := by
    intro t ht
    have hta : |t| ≤ |T| := (abs_le.mpr ht).trans (le_abs_self T)
    have hdist : zetaZeroFreeWidthSharp T / 4 ≤
        ‖perronVertical (zetaContourLeftSharp T) t - 1‖ := by
      have h := Complex.abs_re_le_norm (perronVertical (zetaContourLeftSharp T) t - 1)
      simp only [Complex.sub_re, perronVertical_re, Complex.one_re] at h
      rw [abs_of_nonpos (by linarith [ha.2])] at h
      unfold zetaContourLeftSharp at h ⊢
      linarith
    have hw_pos := zetaZeroFreeWidthSharp_pos T
    have hne : perronVertical (zetaContourLeftSharp T) t ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hdist; linarith
    have hstrip : 1 - zetaZeroFreeWidthSharp t / 4 ≤ zetaContourLeftSharp T := by
      have := zetaZeroFreeWidthSharp_antitone_abs hta
      unfold zetaContourLeftSharp; linarith
    have hb := zetaNegativeLogDerivative_contour_bound_sharp hne (by simpa using hstrip)
      (by simp only [perronVertical_re]; linarith [ha.2])
    simp only [perronVertical_im] at hb
    have hi := one_div_le_one_div_of_le (show 0 < zetaZeroFreeWidthSharp T / 4 by positivity) hdist
    have hAs : zetaLocalErrorBudgetSharp T ≠ 0 := by
      have := zetaLocalErrorBudgetSharp_ge_one T; linarith
    rw [show 1/(zetaZeroFreeWidthSharp T / 4) = 4000 * zetaLocalErrorBudgetSharp T by
      unfold zetaZeroFreeWidthSharp; field_simp [hAs]<;> ring] at hi
    have hD : ‖zetaNegativeLogDerivative (perronVertical (zetaContourLeftSharp T) t)‖ ≤
        4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T :=
      hb.trans (add_le_add hi (zetaContourBoundSharp_mono_abs hta))
    rw [zetaPerronFunction, norm_mul]
    exact (mul_le_mul hD (perronComplexMultiplier_norm_bound_half hx0 ha.1 t)
      (norm_nonneg _) (by
        have := zetaLocalErrorBudgetSharp_ge_one T
        have := zetaContourBoundSharp_nonneg T
        positivity)).trans_eq (by ring)
  have hleft_int : ‖zetaSmoothedPerronTruncated (zetaContourLeftSharp T) x T‖ ≤
      2 * x^(zetaContourLeftSharp T) *
        (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T) := by
    have hC : 0 ≤ 4 * x^(zetaContourLeftSharp T) *
        (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T) := by
      have := zetaContourBoundSharp_nonneg T
      have := zetaLocalErrorBudgetSharp_ge_one T
      have := Real.rpow_nonneg hx0.le (zetaContourLeftSharp T)
      positivity
    have hb := perronFiniteIntegral_norm_of_quadratic_bound hC hT.le hleft_maj
    unfold zetaSmoothedPerronTruncated
    simp_rw [← zetaPerronFunction_vertical]
    rw [norm_mul, show ‖((2*Real.pi:ℝ)⁻¹:ℂ)‖ = (2*Real.pi)⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)] ]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp<;> ring)
  have hhor_side : ∀ t : ℝ, |t| = T →
      ‖∫ r in zetaContourLeftSharp T..σ, zetaPerronFunction x (perronVertical r t)‖ ≤
        (σ - zetaContourLeftSharp T) * x^σ * (1/T + zetaContourBoundSharp T) / T^2 := by
    intro t ht
    have hab' : zetaContourLeftSharp T ≤ σ := ha.2.le.trans hs.1.le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := zetaContourLeftSharp T) (b := σ)
      (f := fun r => zetaPerronFunction x (perronVertical r t))
      (C := x^σ * (1/T + zetaContourBoundSharp T) / T^2)
      (by
        intro r hr
        rw [uIoc_of_le hab'] at hr
        have hr_mem : r ∈ Icc (zetaContourLeftSharp T) σ := ⟨hr.1.le, hr.2⟩
        have ht0 : t ≠ 0 := by intro h0; simp [h0] at ht; linarith
        have ht2 : t^2 = T^2 := by nlinarith [sq_abs t]
        have hd : T ≤ ‖perronVertical r t - 1‖ := by
          have := Complex.abs_im_le_norm (perronVertical r t - 1)
          simpa [ht] using this
        have hne : perronVertical r t ≠ 1 := by
          intro h0; rw [h0, sub_self, norm_zero] at hd; linarith
        have hstrip : 1 - zetaZeroFreeWidthSharp t / 4 ≤ r := by
          have hw := zetaZeroFreeWidthSharp_antitone_abs (show |t| ≤ |T| by rw [ht, abs_of_pos hT])
          have hh := hr_mem.1; unfold zetaContourLeftSharp at hh; linarith
        have hb := zetaNegativeLogDerivative_contour_bound_sharp hne (by simpa using hstrip)
          (by simpa using hr_mem.2.trans hs.2)
        simp only [perronVertical_im] at hb
        have hD : ‖zetaNegativeLogDerivative (perronVertical r t)‖ ≤
            1/T + zetaContourBoundSharp T :=
          hb.trans (add_le_add (one_div_le_one_div_of_le hT hd)
            (zetaContourBoundSharp_mono_abs (by rw [ht, abs_of_pos hT])))
        change ‖zetaPerronFunction x (perronVertical r t)‖ ≤ _
        rw [zetaPerronFunction, norm_mul]
        have hm := mul_le_mul hD (perronComplexMultiplier_norm_bound_height hx1 hr_mem.2 ht0)
          (norm_nonneg _) (by have := zetaContourBoundSharp_nonneg T; positivity)
        rw [ht2] at hm
        exact hm.trans_eq (by ring))
    rw [abs_of_nonneg (sub_nonneg.mpr hab')] at h
    exact h.trans_eq (by ring)
  have hhor_tot : ‖Complex.I / (2*(Real.pi:ℂ)) *
      ((∫ r in zetaContourLeftSharp T..σ, zetaPerronFunction x (perronVertical r (-T))) -
        ∫ r in zetaContourLeftSharp T..σ, zetaPerronFunction x (perronVertical r T))‖ ≤
      (σ - zetaContourLeftSharp T) * x^σ * (1/T + zetaContourBoundSharp T) / (Real.pi * T^2) := by
    have h2norm : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, h2norm,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hsub := (norm_sub_le _ _).trans (add_le_add
      (hhor_side (-T) (by rw [abs_neg, abs_of_pos hT]))
      (hhor_side T (abs_of_pos hT)))
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by field_simp<;> ring)
  have hpow_left : x^(zetaContourLeftSharp T) =
      x * Real.exp (-Real.log x / (4000 * zetaLocalErrorBudgetSharp T)) := by
    rw [Real.rpow_def_of_pos hx0]
    conv_rhs => rw [← Real.exp_log hx0, ← Real.exp_add]
    simp only [Real.log_exp]
    congr 1
    unfold zetaContourLeftSharp zetaZeroFreeWidthSharp
    ring
  have hpow_sig : x^σ = x * Real.exp 1 := rpow_smoothedPerronAbscissa hx
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  let u : ℝ := Real.sqrt (Real.log x)
  have hu : 1 ≤ u := by simpa [u] using Real.sqrt_le_sqrt hl
  have hu2 : 2 ≤ u := by
    have hh : 4 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 4) hx4
    have hh2 := Real.sqrt_le_sqrt hh
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] at hh2
    exact hh2
  have hu0 : 0 ≤ u := by linarith
  have hxu2 : Real.log x = u^2 := (Real.sq_sqrt (by linarith)).symm
  have hT_eq : T = Real.exp u := rfl
  have hA_exp : zetaLocalErrorBudgetSharp (Real.exp u) ≤ zetaContourLinearConstantSharp * u := by
    have h := mul_le_mul_of_nonneg_left (adaptiveEnvelope_exp_le hu2)
      zetaLocalRemainderCoefficientSharp_pos.le
    unfold zetaLocalErrorBudgetSharp zetaContourLinearConstantSharp
    nlinarith only [h, hu]
  have hQ_exp : zetaContourBoundSharp (Real.exp u) ≤ zetaContourQuadraticConstantSharp * u^2 := by
    let L : ℝ := adaptiveEnvelope (Real.exp u)
    have hL : L ≤ bAdaptive * u := adaptiveEnvelope_exp_le hu2
    have hLn : 0 ≤ L := (adaptiveEnvelope_pos (Real.exp u)).le
    have hCn := zetaContourLinearConstantSharp_ge_one
    have hBn := bAdaptive_pos
    have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
    have h1 : 4000 * zetaLocalErrorBudgetSharp (Real.exp u) + 4 ≤
        (4000 * zetaContourLinearConstantSharp + 4) * u := by nlinarith only [hA_exp, hu]
    have h2 : L / Real.log (6/5) ≤ bAdaptive * u / Real.log (6/5) :=
      div_le_div_of_nonneg_right hL hd.le
    have hm := mul_le_mul h1 h2 (div_nonneg hLn hd.le) (by positivity)
    have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u - 1)]
    have h3 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 160 * bAdaptive by positivity)
    have h4 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 160 by norm_num)
    change (4000 * zetaLocalErrorBudgetSharp (Real.exp u) + 4) * (L / Real.log (6/5)) + 160 * L ≤ _
    calc
      _ ≤ (4000 * zetaContourLinearConstantSharp + 4) * u * (bAdaptive * u / Real.log (6/5)) +
          160 * bAdaptive * u^2 := add_le_add hm (by nlinarith only [h3, h4])
      _ = _ := by unfold zetaContourQuadraticConstantSharp<;> ring
  have hnorm_diff : |smoothedMangoldtSum x - x/2| ≤ x * smoothedMangoldtDecayBoundSharp x := by
    have hreal : ‖(smoothedMangoldtSum x : ℂ) - (x:ℂ)/2‖ = |smoothedMangoldtSum x - x/2| := by
      rw [show (smoothedMangoldtSum x : ℂ) - (x:ℂ)/2 =
        ((smoothedMangoldtSum x - x/2 : ℝ) : ℂ) by push_cast<;> ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [← hreal]
    have hwidth : σ - zetaContourLeftSharp T ≤ 2 := by linarith [ha.1, hs.2]
    have hB_pos : 0 ≤ 1/T + zetaContourBoundSharp T := by
      have := zetaContourBoundSharp_nonneg T; positivity
    have hhor' : (σ - zetaContourLeftSharp T) * x^σ * (1/T + zetaContourBoundSharp T) / (Real.pi * T^2) ≤
        x * (2 * Real.exp 1 * (1/T + zetaContourBoundSharp T) / (Real.pi * T^2)) := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwidth (Real.rpow_nonneg hx0.le σ)) hB_pos)
        (by positivity : 0 ≤ Real.pi * T^2)
      exact h.trans_eq (by rw [hpow_sig]<;> ring)
    have htrunc' : (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) ≤
        x * (6 * Real.exp 1 * (Real.log x)^2 / (Real.pi * T)) := by
      have hln : Real.log x ≠ 0 := by linarith
      have heq : (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) =
          2*(σ+1)*x^σ*(Real.log x)^2/(Real.pi*T) := by
        dsimp [σ, smoothedPerronAbscissa]
        field_simp [hln] <;> ring
      rw [heq]
      have hnum : 2*(σ+1) ≤ 6 := by linarith [hs.2]
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hx0.le σ))
          (sq_nonneg (Real.log x))) (by positivity : 0 ≤ Real.pi * T)
      exact h.trans_eq (by rw [hpow_sig]<;> ring)
    have hleft' : 2 * x^(zetaContourLeftSharp T) *
        (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T) =
        x * (2 * Real.exp (-Real.log x / (4000 * zetaLocalErrorBudgetSharp T)) *
          (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T)) := by
      rw [hpow_left]<;> ring
    have hrel_tot : ‖(smoothedMangoldtSum x : ℂ) - (x:ℂ)/2‖ ≤
        x * (2 * Real.exp (-Real.log x / (4000 * zetaLocalErrorBudgetSharp T)) *
            (4000 * zetaLocalErrorBudgetSharp T + zetaContourBoundSharp T) +
          2 * Real.exp 1 * (1/T + zetaContourBoundSharp T) / (Real.pi * T^2) +
          6 * Real.exp 1 * (Real.log x)^2 / (Real.pi * T)) := by
      linarith only [hshift, hleft_int, hhor_tot, hleft', hhor', htrunc']
    refine hrel_tot.trans (mul_le_mul_of_nonneg_left ?_ hx0.le)
    rw [hT_eq]
    have hC := zetaContourLinearConstantSharp_ge_one
    have hD := zetaContourQuadraticConstantSharp_pos
    have hAn := zetaLocalErrorBudgetSharp_ge_one (Real.exp u)
    have huu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u - 1)]
    have hu24 : u^2 ≤ u^4 := by nlinarith [sq_nonneg (u^2 - 1)]
    have hTe : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have hTe2 : Real.exp u ≤ (Real.exp u)^2 := by nlinarith [sq_nonneg (Real.exp u - 1)]
    have hCn : 0 < 4000 * zetaContourLinearConstantSharp := by positivity
    have hAn' : 0 < 4000 * zetaLocalErrorBudgetSharp (Real.exp u) := by positivity
    have hfrac : u / (4000 * zetaContourLinearConstantSharp) ≤
        u^2 / (4000 * zetaLocalErrorBudgetSharp (Real.exp u)) := by
      apply (div_le_div_iff₀ hCn hAn').mpr
      have hm := mul_le_mul_of_nonneg_left hA_exp hu0
      nlinarith only [hm]
    have hleftExp : Real.exp (-Real.log x / (4000 * zetaLocalErrorBudgetSharp (Real.exp u))) ≤
        Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) := by
      apply Real.exp_le_exp.mpr
      rw [hxu2, neg_div, neg_div]
      exact neg_le_neg hfrac
    have hbudget : 4000 * zetaLocalErrorBudgetSharp (Real.exp u) + zetaContourBoundSharp (Real.exp u) ≤
        (4000 * zetaContourLinearConstantSharp + zetaContourQuadraticConstantSharp) * u^2 := by
      have hm := mul_le_mul_of_nonneg_left huu2 (show 0 ≤ zetaContourLinearConstantSharp by linarith only [hC])
      nlinarith only [hm, hA_exp, hQ_exp]
    have h1_part : 2 * Real.exp (-Real.log x / (4000 * zetaLocalErrorBudgetSharp (Real.exp u))) *
        (4000 * zetaLocalErrorBudgetSharp (Real.exp u) + zetaContourBoundSharp (Real.exp u)) ≤
        (2 * (4000 * zetaContourLinearConstantSharp + zetaContourQuadraticConstantSharp)) * u^4 *
          Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) := by
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hleftExp (by norm_num : (0:ℝ) ≤ 2)) hbudget
        (by have := zetaContourBoundSharp_nonneg (Real.exp u); positivity) (by positivity)
      have hp := mul_le_mul_of_nonneg_left hu24
        (show 0 ≤ 2 * (4000 * zetaContourLinearConstantSharp + zetaContourQuadraticConstantSharp) *
          Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) by positivity)
      nlinarith only [hprod, hp]
    have hunit : u / (4000 * zetaContourLinearConstantSharp) ≤ u :=
      (div_le_iff₀ hCn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hC hu0, hu0])
    have hinv : (Real.exp u)⁻¹ ≤ Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hunit)
    have hinv2 : ((Real.exp u)^2)⁻¹ ≤ Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) :=
      ((inv_le_inv₀ (by positivity) (Real.exp_pos u)).mpr hTe2).trans hinv
    have hhorNum : 1 / Real.exp u + zetaContourBoundSharp (Real.exp u) ≤
        (1 + zetaContourQuadraticConstantSharp) * u^2 := by
      have hi : 1 / Real.exp u ≤ 1 := (one_div_le_one_div_of_le (by norm_num) hTe).trans_eq (by norm_num)
      nlinarith only [hi, hQ_exp, hu, huu2]
    have h2_part : 2 * Real.exp 1 * (1 / Real.exp u + zetaContourBoundSharp (Real.exp u)) /
        (Real.pi * (Real.exp u)^2) ≤
        (2 * Real.exp 1 * (1 + zetaContourQuadraticConstantSharp) / Real.pi) * u^4 *
          Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) := by
      have hprod := mul_le_mul hhorNum hinv2 (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * Real.exp 1 / Real.pi by positivity)
      have hp := mul_le_mul_of_nonneg_left hu24
        (show 0 ≤ (2 * Real.exp 1 * (1 + zetaContourQuadraticConstantSharp) / Real.pi) *
          Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) by positivity)
      simp only [div_eq_mul_inv, mul_inv_rev] at hm hp ⊢
      nlinarith only [hm, hp]
    have h3_part : 6 * Real.exp 1 * (Real.log x)^2 / (Real.pi * Real.exp u) ≤
        (6 * Real.exp 1 / Real.pi) * u^4 * Real.exp (-u / (4000 * zetaContourLinearConstantSharp)) := by
      have hm := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (6 * Real.exp 1 / Real.pi) * u^4 by positivity)
      rw [hxu2]
      simp only [div_eq_mul_inv, mul_inv_rev] at hm ⊢
      nlinarith only [hm]
    have hu4 : u^4 = (Real.log x)^2 := by rw [hxu2]<;> ring
    unfold smoothedMangoldtDecayBoundSharp smoothedMangoldtDecayCoefficientSharp
    simp only [← hu4] at h3_part ⊢
    simp only [div_eq_mul_inv, mul_inv_rev] at h1_part h2_part h3_part ⊢
    dsimp only [u] at h1_part h2_part h3_part ⊢
    nlinarith only [h1_part, h2_part, h3_part]
  have he : smoothedMangoldtSum x / x - 1/2 = (smoothedMangoldtSum x - x/2) / x := by
    rw [sub_div, div_right_comm x 2 x, div_self hx0.ne']
  rw [he, abs_div, abs_of_pos hx0]
  exact (div_le_iff₀ hx0).mpr (by simpa only [mul_comm] using hnorm_diff)


end
end JacobsthalFormal.V6Transfer.EnvelopeTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V6Transfer.EnvelopeTransfer
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
noncomputable section
/-- Sharpened unsmoothed von Mangoldt error bound for x >= 2e. -/
theorem mangoldtSummatory_explicit_decay_sharp {x : ℝ} (hx : 2 * Real.exp 4 ≤ x) :
    |mangoldtSummatory x / x - 1| ≤ mangoldtExplicitErrorSharp x := by
  have he1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hx0 : 0 < x := by linarith
  have henv_pos : 0 < mangoldtLocalEnvelopeSharp x := by
    have hl : 0 < Real.log (2*x) := Real.log_pos (by linarith)
    have := smoothedMangoldtDecayCoefficientSharp_pos
    unfold mangoldtLocalEnvelopeSharp
    positivity
  let θ : ℝ := Real.sqrt (mangoldtLocalEnvelopeSharp x) /
    (1 + 2 * Real.sqrt (mangoldtLocalEnvelopeSharp x))
  have hθ_pos : 0 < θ := by dsimp [θ]; have := Real.sqrt_pos.mpr henv_pos; positivity
  have hθ_half : θ < 1/2 := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.sqrt_nonneg (mangoldtLocalEnvelopeSharp x)]
  have h : 0 < θ * x := mul_pos hθ_pos hx0
  have hxh : Real.exp 4 ≤ x - θ * x := by
    have := mul_le_mul_of_nonneg_right hθ_half.le hx0.le
    nlinarith
  have hsec := mangoldtSummatory_secant_bounds h (by nlinarith : θ * x < x)
  have hb_int : ∀ y : ℝ, Real.exp 4 ≤ y → y ∈ Icc (x/2) (2*x) →
      |integratedMangoldtSum y - y^2/2| ≤ y^2 * mangoldtLocalEnvelopeSharp x := by
    intro y hye hy_int
    have hy0 : 0 < y := (Real.exp_pos 4).trans_le hye
    have hid : integratedMangoldtSum y - y^2/2 = y^2 * (smoothedMangoldtSum y / y - 1/2) := by
      rw [integratedMangoldtSum_eq_mul_smoothed hy0]; field_simp<;> ring
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg y)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
    refine (smoothedMangoldtSum_decay_bound_sharp hye).trans ?_
    have hl0 := Real.log_le_log (by linarith : 0 < x/2) hy_int.1
    have hl1 := Real.log_le_log hy0 hy_int.2
    have hyn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hsq : (Real.log y)^2 ≤ (Real.log (2*x))^2 := by nlinarith
    have hC : 0 < 4000 * zetaContourLinearConstantSharp := by
      have := zetaContourLinearConstantSharp_ge_one; positivity
    have hexp : Real.exp (-Real.sqrt (Real.log y) / (4000 * zetaContourLinearConstantSharp)) ≤
        Real.exp (-Real.sqrt (Real.log (x/2)) / (4000 * zetaContourLinearConstantSharp)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Real.sqrt_le_sqrt hl0)) hC.le)
    unfold smoothedMangoldtDecayBoundSharp mangoldtLocalEnvelopeSharp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq smoothedMangoldtDecayCoefficientSharp_pos.le)
      hexp (Real.exp_pos _).le (mul_nonneg smoothedMangoldtDecayCoefficientSharp_pos.le (sq_nonneg _))
  have he0 := abs_le.mp (hb_int x (by linarith) ⟨by linarith, by linarith⟩)
  have heL := abs_le.mp (hb_int (x - θ*x) hxh ⟨by nlinarith, by nlinarith⟩)
  have heU := abs_le.mp (hb_int (x + θ*x) (by linarith) ⟨by nlinarith, by nlinarith⟩)
  have hsL := (div_le_iff₀ h).mp hsec.1
  have hsU := (le_div_iff₀ h).mp hsec.2
  let U : ℝ := mangoldtLocalEnvelopeSharp x
  have hθ2 : θ^2 ≤ 1/4 := by nlinarith
  have hcoef_L : x^2 * U + (x - θ*x)^2 * U ≤ (9/4) * x^2 * U := by
    have hcoef : 1+(1-θ)^2 ≤ (9/4:ℝ) := by nlinarith only [hθ2, hθ_pos]
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg x) henv_pos.le)
    nlinarith only [hm]
  have hcoef_U : (x + θ*x)^2 * U + x^2 * U ≤ (9/2) * x^2 * U := by
    have hcoef : (1+θ)^2+1 ≤ (9/2:ℝ) := by nlinarith only [hθ2, hθ_half]
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg x) henv_pos.le)
    nlinarith only [hm]
  have habs_psi : |mangoldtSummatory x - x| ≤ (θ*x)/2 + ((9/2)*x^2*U)/(θ*x) := by
    apply abs_le.mpr
    constructor
    · have hd : (θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U ≤ (θ*x)*mangoldtSummatory x := by
        nlinarith [hsL, he0.1, heL.2, hcoef_L, mul_nonneg (sq_nonneg x) henv_pos.le]
      have hdiv : ((θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U)/(θ*x) ≤ mangoldtSummatory x :=
        (div_le_iff₀ h).mpr (by rw [mul_comm (mangoldtSummatory x)]; exact hd)
      have heq : ((θ*x)*x - (θ*x)^2/2 - (9/2)*x^2*U)/(θ*x) =
          x - (θ*x)/2 - ((9/2)*x^2*U)/(θ*x) := by field_simp [h.ne']<;> ring
      rw [heq] at hdiv
      linarith only [hdiv]
    · have hu_b : (θ*x)*mangoldtSummatory x ≤ (θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U := by
        nlinarith [hsU, heU.2, he0.1, hcoef_U, mul_nonneg (sq_nonneg x) henv_pos.le]
      have hdiv : mangoldtSummatory x ≤ ((θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U)/(θ*x) :=
        (le_div_iff₀ h).mpr (by rw [mul_comm (mangoldtSummatory x)]; exact hu_b)
      have heq : ((θ*x)*x + (θ*x)^2/2 + (9/2)*x^2*U)/(θ*x) =
          x + (θ*x)/2 + ((9/2)*x^2*U)/(θ*x) := by field_simp [h.ne']<;> ring
      rw [heq] at hdiv
      linarith only [hdiv]
  have hrel : |mangoldtSummatory x / x - 1| ≤ θ/2 + (9/2)*U/θ := by
    rw [show mangoldtSummatory x / x - 1 = (mangoldtSummatory x - x) / x by field_simp [hx0.ne']<;> ring,
      abs_div, abs_of_pos hx0]
    exact (div_le_div_of_nonneg_right habs_psi hx0.le).trans_eq (by field_simp [hx0.ne', hθ_pos.ne']<;> ring)
  have hdiv_θ : U / θ = Real.sqrt U + 2 * U := by
    dsimp [θ]
    have hs := Real.sq_sqrt henv_pos.le
    have hsp := Real.sqrt_pos.mpr henv_pos
    field_simp [hsp.ne']
    nlinarith only [hs]
  have hθ_le : θ ≤ Real.sqrt U := by
    dsimp [θ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (Real.sqrt U)]
  rw [mul_div_assoc, hdiv_θ] at hrel
  unfold mangoldtExplicitErrorSharp
  dsimp [U] at hrel hθ_le
  linarith

/-- Sharpened inverse-cubic Chebyshev theta decay with C_sharp (~9.963e120). -/
theorem primeThetaSummatory_log_cube_decay_sharp {x : ℝ} (hx4 : 2 * Real.exp 4 ≤ x) :
    |primeThetaSummatory x / x - 1| ≤ primeThetaLogDecayConstantSharp / (Real.log (x/2))^3 := by
  have hx : 2*Real.exp 1 ≤ x := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤4)) (by norm_num : (0:ℝ)≤2)).trans hx4
  have hx2 : Real.exp 1 ≤ x/2 := by linarith
  have hx2p := (Real.exp_pos 1).trans_le hx2
  have hl : 1 ≤ Real.log (x/2) := by simpa using Real.log_le_log (Real.exp_pos 1) hx2
  have hl0 : 0 < Real.log (x/2) := by linarith
  let k : ℝ := 4000 * zetaContourLinearConstantSharp
  have hk : 0 < k := by dsimp [k]; have := zetaContourLinearConstantSharp_ge_one; positivity
  have hpow : (Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k) ≤
      (Nat.factorial 16 : ℝ) * k^16 := by
    let u := Real.sqrt (Real.log (x/2))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hf : (0:ℝ) < Nat.factorial 16 := by exact_mod_cast Nat.factorial_pos 16
    have hp := Real.pow_div_factorial_le_exp (u / k) (div_nonneg hu hk.le) 16
    have h1 : u^16 ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) := by
      have h2 := (div_le_iff₀ hf).mp hp
      rw [div_pow] at h2
      have h3 := (div_le_iff₀ (pow_pos hk 16)).mp h2
      nlinarith only [h3]
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u / k)).le
    have hexp1 : Real.exp (u / k) * Real.exp (-u / k) = 1 := by
      rw [← Real.exp_add, show u/k + -u/k = 0 by ring, Real.exp_zero]
    have hu16 : u^16 = (Real.log (x/2))^8 := by
      dsimp [u]; rw [show 16 = 2 * 8 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    calc
      (Real.log (x/2))^8 * Real.exp (-u / k) = u^16 * Real.exp (-u / k) := by rw [hu16]
      _ ≤ ((Nat.factorial 16 : ℝ) * k^16) * Real.exp (u / k) * Real.exp (-u / k) := h4
      _ = (Nat.factorial 16 : ℝ) * k^16 := by rw [mul_assoc, hexp1, mul_one]
  have hlog2x : (Real.log (2*x))^2 ≤ (1 + Real.log 4)^2 * (Real.log (x/2))^2 := by
    have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
    have he : Real.log (2*x) = Real.log 4 + Real.log (x/2) := by
      rw [show 2*x = 4*(x/2) by ring, Real.log_mul (by norm_num) hx2p.ne']
    have hb : Real.log (2*x) ≤ (1 + Real.log 4) * Real.log (x/2) := by
      rw [he]; nlinarith [mul_le_mul_of_nonneg_left hl h4]
    have hn : 0 ≤ Real.log (2*x) := by rw [he]; linarith
    nlinarith [mul_self_le_mul_self hn hb]
  have henv6 : mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤ mangoldtLogDecayConstantSharp := by
    calc
      mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 ≤
          smoothedMangoldtDecayCoefficientSharp * ((1 + Real.log 4)^2 * (Real.log (x/2))^2) *
            Real.exp (-Real.sqrt (Real.log (x/2)) / k) * (Real.log (x/2))^6 := by
        unfold mangoldtLocalEnvelopeSharp
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog2x smoothedMangoldtDecayCoefficientSharp_pos.le)
            (Real.exp_pos _).le) (pow_nonneg hl0.le 6)
      _ = ((1 + Real.log 4)^2 * smoothedMangoldtDecayCoefficientSharp) *
          ((Real.log (x/2))^8 * Real.exp (-Real.sqrt (Real.log (x/2)) / k)) := by ring
      _ ≤ mangoldtLogDecayConstantSharp := by
        have hm := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (sq_nonneg (1 + Real.log 4)) smoothedMangoldtDecayCoefficientSharp_pos.le)
        simpa only [mangoldtLogDecayConstantSharp, k, mul_assoc] using hm
  have hu_nonneg : 0 ≤ mangoldtLocalEnvelopeSharp x := by
    unfold mangoldtLocalEnvelopeSharp
    have := smoothedMangoldtDecayCoefficientSharp_pos
    positivity
  have hsqrt_b : Real.sqrt (mangoldtLocalEnvelopeSharp x) * (Real.log (x/2))^3 ≤
      Real.sqrt mangoldtLogDecayConstantSharp := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = mangoldtLocalEnvelopeSharp x * (Real.log (x/2))^6 := by
        rw [mul_pow, Real.sq_sqrt hu_nonneg]<;> ring
      _ ≤ _ := henv6
  have hL36 : (Real.log (x/2))^3 ≤ (Real.log (x/2))^6 := by
    have hL3 : 1 ≤ (Real.log (x/2))^3 := one_le_pow₀ hl
    nlinarith [sq_nonneg ((Real.log (x/2))^3 - 1)]
  have hu3 := (mul_le_mul_of_nonneg_left hL36 hu_nonneg).trans henv6
  have hpsi_cube : mangoldtExplicitErrorSharp x ≤
      (5 * Real.sqrt mangoldtLogDecayConstantSharp + 9 * mangoldtLogDecayConstantSharp) /
        (Real.log (x/2))^3 := by
    apply (le_div_iff₀ (pow_pos hl0 3)).mpr
    unfold mangoldtExplicitErrorSharp
    nlinarith only [hsqrt_b, hu3]
  have hx1 : 1 ≤ x := by have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1); linarith
  have hx0 : 0 < x := by linarith
  have hgap : |primeThetaSummatory x / x - 1| ≤
      |mangoldtSummatory x / x - 1| + (Real.sqrt x / 3 + 3) * Real.log x / x := by
    rw [show primeThetaSummatory x / x - 1 =
      (mangoldtSummatory x / x - 1) - (mangoldtSummatory x - primeThetaSummatory x) / x by ring]
    calc
      _ ≤ |mangoldtSummatory x / x - 1| + |(mangoldtSummatory x - primeThetaSummatory x) / x| :=
        abs_sub _ _
      _ = |mangoldtSummatory x / x - 1| + (mangoldtSummatory x - primeThetaSummatory x) / x := by
        rw [abs_of_nonneg (div_nonneg (mangoldt_primeTheta_gap_nonneg x) hx0.le)]
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right (mangoldt_primeTheta_gap_bound hx1) hx0.le)
  refine hgap.trans ((add_le_add ((mangoldtSummatory_explicit_decay_sharp hx4).trans hpsi_cube)
    (primePowerCorrection_log_cube_bound hx)).trans_eq ?_)
  unfold primeThetaLogDecayConstantSharp
  ring


end
end JacobsthalFormal.V6Transfer.EnvelopeTransfer

namespace JacobsthalFormal.V6Transfer
noncomputable section
theorem primeTheta_log_cube_CAdaptive_small5 {x : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hx4 : x ≤ Real.exp 5) :
    |primeThetaSummatory x/x-1| ≤ CAdaptive/(Real.log (x/2))^3 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : Real.log x ≤ 5 := by simpa using Real.log_le_log hx0 hx4
  have hL : 1 ≤ Real.log (x/2) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x/2 by linarith)
  have hL4 : Real.log (x/2) ≤ 5 := (Real.log_le_log (by positivity) (by linarith : x/2≤x)).trans hlx
  obtain ⟨hn,hu⟩ := primeThetaSummatory_nonneg_and_le hx1
  have hnorm0 : 0 ≤ primeThetaSummatory x/x := div_nonneg hn hx0.le
  have hnorm4 : primeThetaSummatory x/x ≤ 5 := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlx hx0.le]
  have hb : |primeThetaSummatory x/x-1| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := pow_le_pow_left₀ (show 0≤Real.log (x/2) by linarith) hL4 3
  have hC := CAdaptive_ge_1280
  apply hb.trans
  apply (le_div_iff₀ (by positivity : 0 < (Real.log (x/2))^3)).mpr
  norm_num at hp
  linarith

theorem primeTheta_log_cube_CAdaptive {x : ℝ} (hx : 2*Real.exp 1≤x) :
    |primeThetaSummatory x/x-1| ≤ CAdaptive/(Real.log (x/2))^3 := by
  by_cases hbig : 2*Real.exp 4 ≤ x
  · exact EnvelopeTransfer.primeThetaSummatory_log_cube_decay_sharp hbig
  · have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hb : 2*Real.exp 4 ≤ Real.exp 5 := by
      calc
        _ ≤ Real.exp 1*Real.exp 4 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 4).le
        _ = _ := by rw [←Real.exp_add];norm_num
    exact primeTheta_log_cube_CAdaptive_small5 hx ((le_of_not_ge hbig).trans hb)

theorem weighted_CAdaptive_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |mertensWeightedRemainder a-mertensWeightedConstant| ≤ 6*CAdaptive/(Real.log a)^2 := by
  apply weighted_CAdaptive_of_large_theta _ ha
  intro x hx
  have hb : 2*Real.exp 1≤Real.exp 4 := by
    have htwo : (2:ℝ)≤Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
    calc
      _ ≤ Real.exp 3*Real.exp 1 := mul_le_mul_of_nonneg_right htwo (Real.exp_pos 1).le
      _ = _ := by rw [←Real.exp_add];norm_num
  exact primeTheta_log_cube_CAdaptive (hb.trans hx)

theorem harmonic_CAdaptive_unconditional {a : ℝ} (ha : 2*Real.exp 1≤a) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*CAdaptive/(Real.log a)^3 := by
  apply harmonic_CAdaptive_of_weighted_square ha
  intro t ht
  exact weighted_CAdaptive_unconditional (ha.trans ht)

end
end JacobsthalFormal.V6Transfer


namespace JacobsthalFormal.V6Transfer
theorem displayed_adaptive_constants :
    bAdaptive≤(1413864/10^6:ℝ) ∧ cAdaptive≤(67248021/10^6:ℝ) ∧
    dAdaptive≤(2086232:ℝ) ∧ eAdaptive≤(8320704:ℝ) ∧
    aAdaptive≤(7448344/10^6:ℝ)*(10:ℝ)^107 ∧
    CAdaptive≤(6703509/10^6:ℝ)*(10:ℝ)^108 := by
  refine ⟨bAdaptive_upper,?_,?_,?_,?_,?_⟩
  · linarith only [cAdaptive_upper_precise]
  · linarith only [dAdaptive_upper_precise]
  · linarith only [eAdaptive_upper_precise]
  · linarith only [aAdaptive_upper_precise]
  · linarith only [CAdaptive_upper]
end JacobsthalFormal.V6Transfer
