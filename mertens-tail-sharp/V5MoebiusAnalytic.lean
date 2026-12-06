import JacobsthalFormal.PrimeCountingExplicitV227
import V5MoebiusRatio
import V5MoebiusCenter
import V5HarmonicTransfer
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer
open Set Metric Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def moebiusOuter (t : ℝ) : ℝ := 3*|t|^2+21*|t|+37
def moebiusLogScale (t : ℝ) : ℝ :=
  Real.log ((29/18:ℝ)*moebiusOuter t/Real.sqrt (1+t^2))

theorem moebius_polynomial_identity (a : ℝ) :
    9*a^3+126*a^2-706*a+1554 =
      9*a^3+126*(a-353/126)^2+71195/126 := by ring

theorem moebius_outer_square_lower (t : ℝ) :
    37^2*(1+t^2) ≤ (moebiusOuter t)^2 := by
  have ha := abs_nonneg t
  have habs : |t|^2=t^2 := sq_abs t
  have hpos : 0 ≤ |t| * (9*|t|^3+126*(|t|-353/126)^2+71195/126) := by positivity
  have hid : (moebiusOuter t)^2-37^2*(1+t^2) =
      |t| * (9*|t|^3+126*(|t|-353/126)^2+71195/126) := by
    unfold moebiusOuter
    rw [←habs]
    ring
  linarith

theorem moebius_outer_div_sqrt_lower (t : ℝ) :
    37 ≤ moebiusOuter t/Real.sqrt (1+t^2) := by
  have hs : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.2 (by positivity)
  have he := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  have hm : 0 ≤ moebiusOuter t := by unfold moebiusOuter; positivity
  apply (le_div_iff₀ hs).mpr
  nlinarith [moebius_outer_square_lower t]

theorem moebiusLogScale_zero_le (t : ℝ) :
    moebiusLogScale 0 ≤ moebiusLogScale t := by
  have h := moebius_outer_div_sqrt_lower t
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<(29/18)*37)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤29/18))
  simpa [moebiusLogScale,moebiusOuter,mul_div_assoc] using hl

theorem moebiusLogScale_pos (t : ℝ) : 0 < moebiusLogScale t := by
  have h0 : 0 < moebiusLogScale 0 := by
    simp only [moebiusLogScale,moebiusOuter,abs_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add,Real.sqrt_one,div_one]
    exact Real.log_pos (by norm_num)
  exact h0.trans_le (moebiusLogScale_zero_le t)

theorem reflected_center_lower_moebius (t : ℝ) :
    (18/29:ℝ)*Real.sqrt (1+t^2) ≤ ‖zetaReflectedFunction ((2:ℂ)+Complex.I*t) ((2:ℂ)+Complex.I*t)‖ :=
  (zetaPoleRemoved_center_lower_two_moebius t).trans (zetaReflectedFunction_center_ge _)

theorem zetaReflectedFunction_logDerivative_bound_sharp_moebius (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      40 * moebiusLogScale t := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := moebiusLogScale t
  have hB : 0 < B := moebiusLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re ≤ B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) := closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by positivity : (0:ℝ) < (18/29)*Real.sqrt (1+t^2))
      (reflected_center_lower_moebius t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    have heq : (1+3*(|t|+3)*(|t|+4))/((18/29:ℝ)*Real.sqrt (1+t^2)) =
        (29/18:ℝ)*moebiusOuter t/Real.sqrt (1+t^2) := by
      unfold moebiusOuter
      field_simp <;> ring_nf <;> simp only [sq_abs]
    simpa only [B, moebiusLogScale, heq] using h
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (1:ℝ) < 5/4)
    hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hb
  exact hb.trans_eq (by ring)

theorem zetaReflectedFunction_logDerivative_bound_extended_sharp_moebius (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/8)) :
    ‖deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z /
      zetaReflectedFunction ((2:ℂ)+Complex.I*t) z‖ ≤
      160 * moebiusLogScale t := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  let B : ℝ := moebiusLogScale t
  have hB : 0 < B := moebiusLogScale_pos t
  obtain ⟨P, hPc, hP, hPd, he⟩ := zetaReflectedFunction_exists_log c
  have hRe : ∀ w ∈ ball c (5/4), (P w).re ≤ B := by
    intro w hw
    have hwc : w ∈ closedBall c (5/4) := ball_subset_closedBall hw
    have hwR : w ∈ closedBall c (3/2) := closedBall_subset_closedBall (by norm_num) hwc
    have h := normalized_disk_log_re_le (by positivity : (0:ℝ) < (18/29)*Real.sqrt (1+t^2))
      (reflected_center_lower_moebius t) (zetaReflectedFunction_disk_upper t hwR)
      (zetaReflectedFunction_ne_zero hwc) (he w hw)
    have heq : (1+3*(|t|+3)*(|t|+4))/((18/29:ℝ)*Real.sqrt (1+t^2)) =
        (29/18:ℝ)*moebiusOuter t/Real.sqrt (1+t^2) := by
      unfold moebiusOuter
      field_simp <;> ring_nf <;> simp only [sq_abs]
    simpa only [B, moebiusLogScale, heq] using h
  have hb := disk_realPart_deriv_bound_sharp hB (by norm_num) (by norm_num : (9/8:ℝ) < 5/4)
    hP hPc hRe hz
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  rw [(hPd z hzin).deriv] at hb
  exact hb.trans_eq (by ring)

theorem moebiusLogScale_exp_le {u : ℝ} (hu : 1 ≤ u) :
    moebiusLogScale (Real.exp u) ≤ bMoeb*u := by
  let q : ℝ := (29/18)*(3+21/Real.exp 1+37/(Real.exp 1)^2)
  have he : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have ht : 0 < Real.exp u := Real.exp_pos u
  have hq : 1 < q := by
    dsimp [q]
    have h1 : 0 ≤ 21/Real.exp 1 := by positivity
    have h2 : 0 ≤ 37/(Real.exp 1)^2 := by positivity
    nlinarith
  have hm : 0 < moebiusOuter (Real.exp u) := by unfold moebiusOuter; positivity
  have hs : Real.exp u ≤ Real.sqrt (1+(Real.exp u)^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : (29/18:ℝ)*moebiusOuter (Real.exp u)/Real.exp u ≤ Real.exp u*q := by
    calc
      _ = (29/18:ℝ)*Real.exp u*(3+21/Real.exp u+37/(Real.exp u)^2) := by
        unfold moebiusOuter
        rw [abs_of_pos ht]
        field_simp
        <;> ring
      _ ≤ (29/18:ℝ)*Real.exp u*(3+21/Real.exp 1+37/(Real.exp 1)^2) := by
        gcongr
      _ = _ := by dsimp [q]; ring
  have hlq : 0 < Real.log q := Real.log_pos hq
  calc
    moebiusLogScale (Real.exp u) ≤ Real.log ((29/18:ℝ)*moebiusOuter (Real.exp u)/Real.exp u) := by
      apply Real.log_le_log (by unfold moebiusOuter; positivity)
      exact div_le_div_of_nonneg_left (by positivity) ht hs
    _ ≤ Real.log (Real.exp u*q) := Real.log_le_log (by positivity) hb
    _ = u+Real.log q := by rw [Real.log_mul ht.ne' (by linarith : q≠0),Real.log_exp]
    _ ≤ bMoeb*u := by unfold bMoeb; dsimp [q] at *; nlinarith

theorem zetaDiskZeroCount_le_moebius (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (5/4):ℝ) ≤ moebiusLogScale t/Real.log (6/5) := by
  have h := entire_disk_zero_count_log zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) ((2:ℂ)+Complex.I*t)
    (r := 5/4) (R := 3/2) (L := (18/29)*Real.sqrt (1+t^2))
    (M := 1+3*(|t|+3)*(|t|+4)) (by norm_num) (by norm_num)
    (by positivity) (zetaPoleRemoved_center_lower_two_moebius t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1)
    (fun z hz => zetaPoleRemoved_disk_upper t (sphere_subset_closedBall hz))
  have heq : (1+3*(|t|+3)*(|t|+4))/((18/29:ℝ)*Real.sqrt (1+t^2)) =
      (29/18:ℝ)*moebiusOuter t/Real.sqrt (1+t^2) := by
    unfold moebiusOuter
    field_simp <;> ring_nf <;> simp only [sq_abs]
  rw [heq, show (3/2:ℝ)/(5/4)=6/5 by norm_num] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<6/5))).mpr h

theorem zetaReflectedCorrection_log_bound_moebius (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4))
      zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z‖ ≤
      (5/4:ℝ)*(moebiusLogScale t/Real.log (6/5)) := by
  have h := reflectedZeroCorrection_norm_le
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros _ a _).mp ha).1)
    (mem_closedBall_iff_norm.mp hz)
  exact h.trans (mul_le_mul_of_nonneg_left (zetaDiskZeroCount_le_moebius t) (by norm_num))

theorem zetaLocalAnalyticRemainder_log_bound_moebius (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1) :
    ‖zetaLocalAnalyticRemainder ((2:ℂ)+Complex.I*t) z‖ ≤
      zetaLocalRemainderCoefficientSharp*moebiusLogScale t := by
  have h := norm_sub_le
    (-deriv (zetaReflectedFunction ((2:ℂ)+Complex.I*t)) z/zetaReflectedFunction ((2:ℂ)+Complex.I*t) z)
    (reflectedZeroCorrection (zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4)) zetaZeroMultiplicity ((2:ℂ)+Complex.I*t) z)
  simp only [neg_div,norm_neg] at h
  have h2 := h.trans (add_le_add (zetaReflectedFunction_logDerivative_bound_sharp_moebius t hz)
    (zetaReflectedCorrection_log_bound_moebius t hz))
  unfold zetaLocalRemainderCoefficientSharp
  convert h2 using 1 <;> (try unfold zetaLocalAnalyticRemainder) <;> ring

theorem CMoeb_ge_1280 : (1280:ℝ) ≤ CMoeb := by
  have ha := aMoeb_pos
  have hs := Real.sqrt_nonneg aMoeb
  unfold CMoeb
  linarith

theorem primeTheta_log_cube_CMoeb_small {x : ℝ} (hx : 2*Real.exp 1 ≤ x)
    (hx4 : x ≤ Real.exp 4) :
    |primeThetaSummatory x/x-1| ≤ CMoeb/(Real.log (x/2))^3 := by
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
  have hC := CMoeb_ge_1280
  apply hb.trans
  apply (le_div_iff₀ (by positivity : 0 < (Real.log (x/2))^3)).mpr
  norm_num at hp
  linarith

theorem weighted_CMoeb_of_large_theta (hBig : ∀ x : ℝ, Real.exp 4 ≤ x →
      |primeThetaSummatory x/x-1| ≤ CMoeb/(Real.log (x/2))^3)
    {a : ℝ} (ha : 2 * Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a - mertensWeightedConstant| ≤
      6 * CMoeb / (Real.log a)^2 := by
  have hTheta {x : ℝ} (hx : 2*Real.exp 1≤x) :
      |primeThetaSummatory x/x-1| ≤ CMoeb/(Real.log (x/2))^3 := by
    by_cases hh : x≤Real.exp 4
    · exact primeTheta_log_cube_CMoeb_small hx hh
    · exact hBig x (le_of_not_ge hh)
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have ha2 : 2 < a := by linarith
  have htail_abs : |∫ t in Ioi a, primeThetaWeightedError t| ≤
      CMoeb / (2 * (Real.log (a/2))^2) := by
    have hnorm := norm_integral_le_integral_norm
      (f := primeThetaWeightedError) (μ := volume.restrict (Ioi a))
    simp only [Real.norm_eq_abs] at hnorm
    have hmono := integral_mono_ae (primeThetaWeightedError_integrable ha).abs
      ((primeThetaLogCubicKernel_integrable ha2).const_mul CMoeb)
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
      CMoeb / (Real.log (a/2))^3 +
        CMoeb / (2 * (Real.log (a/2))^2) := by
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
  have hb := div_le_div_of_nonneg_left CMoeb_pos.le (pow_pos hLp 2) hpow
  calc
    _ ≤ CMoeb / (Real.log (a/2))^3 +
        CMoeb / (2 * (Real.log (a/2))^2) := hsum_err
    _ ≤ 3 * CMoeb / (2 * (Real.log (a/2))^2) :=
      (add_le_add hb le_rfl).trans_eq (by ring)
    _ ≤ 6 * CMoeb / (Real.log a)^2 := by
      apply (div_le_div_iff₀ (by positivity) (pow_pos hlp 2)).mpr
      have hm := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 3 * CMoeb from
          mul_nonneg (by norm_num) CMoeb_pos.le)
      nlinarith only [hm]

/-- Explicit specialization point: the new weighted remainder estimate is still required. -/
theorem harmonic_CMoeb_of_weighted_square {a : ℝ} (ha : 2*Real.exp 1 ≤ a)
    (hR : ∀ t : ℝ, a ≤ t →
      |mertensWeightedRemainder t-mertensWeightedConstant| ≤ 6*CMoeb/(Real.log t)^2) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*CMoeb/(Real.log a)^3 := by
  exact harmonic_cube_of_weighted_square ha CMoeb_pos.le hR

end
end JacobsthalFormal.V5Transfer
