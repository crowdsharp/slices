import V5MoebiusEnvelope
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer.EnvelopeTransfer
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section
def zetaLocalRemainderCoefficientSharp : ℝ := 40 + (5/4:ℝ) / Real.log (6/5)

def zetaLocalErrorBudgetSharp (t : ℝ) : ℝ :=
  1 + zetaLocalRemainderCoefficientSharp * moebiusEnvelope (t)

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
      zetaLocalRemainderCoefficientSharp * moebiusEnvelope (t) := by
  exact (zetaLocalAnalyticRemainder_log_bound_moebius t hz).trans
    (mul_le_mul_of_nonneg_left (moebiusLogScale_le_envelope t)
      JacobsthalFormal.zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaNegativeLogDerivative_local_error_bound_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    ‖zetaNegativeLogDerivative z - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a))‖ ≤
      zetaLocalRemainderCoefficientSharp * moebiusEnvelope (t) := by
  rw [zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp hn, add_sub_cancel_left]
  exact zetaLocalAnalyticRemainder_log_bound_sharp t hz

theorem zetaLocalErrorBudgetSharp_ge_one (t : ℝ) : 1 ≤ zetaLocalErrorBudgetSharp t := by
  have h := mul_pos zetaLocalRemainderCoefficientSharp_pos (moebiusEnvelope_pos t)
  unfold zetaLocalErrorBudgetSharp
  linarith

theorem zetaLocalErrorBudgetSharp_zero_le (t : ℝ) :
    zetaLocalErrorBudgetSharp 0 ≤ zetaLocalErrorBudgetSharp t := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (moebiusEnvelope_zero_le t)
    zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaLocalErrorBudgetSharp_double_le (t : ℝ) :
    zetaLocalErrorBudgetSharp (2*t) ≤ 2 * zetaLocalErrorBudgetSharp t := by
  have h := mul_le_mul_of_nonneg_left (moebiusEnvelope_double_le t)
    zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  nlinarith

theorem zetaLocalErrorBudgetSharp_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaLocalErrorBudgetSharp u ≤ 2 * zetaLocalErrorBudgetSharp t := by
  have h := mul_le_mul_of_nonneg_left (moebiusEnvelope_nearby hut)
    zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  nlinarith

theorem zetaLocalErrorBudgetSharp_mono_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaLocalErrorBudgetSharp u ≤ zetaLocalErrorBudgetSharp t := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (moebiusEnvelope_mono_abs hut)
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
    (moebiusEnvelope (t) / Real.log (6/5)) +
    160 * moebiusEnvelope (t)

theorem zetaPoleRemoved_logDerivative_contour_bound_sharp {s : ℂ}
    (hs : 1 - zetaZeroFreeWidthSharp s.im / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ ≤ zetaContourBoundSharp s.im := by
  let c : ℂ := (2:ℂ)+Complex.I*s.im
  let N : ℝ := zetaDiskZeroCount c (5/4)
  let L : ℝ := moebiusEnvelope (s.im)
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
  have hH := (zetaReflectedFunction_logDerivative_bound_extended_sharp_moebius s.im hmem).trans
    (mul_le_mul_of_nonneg_left (moebiusLogScale_le_envelope s.im) (by norm_num : (0:ℝ)≤160))
  have hC := reflectedZeroCorrection_outer_bound (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1) houter
  have hcount : N ≤ L / Real.log (6/5) := (zetaDiskZeroCount_le_moebius s.im).trans
    (div_le_div_of_nonneg_right (moebiusLogScale_le_envelope s.im) (Real.log_pos (by norm_num : (1:ℝ)<6/5)).le)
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
end JacobsthalFormal.V5Transfer.EnvelopeTransfer
