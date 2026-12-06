import JacobsthalFormal.DiskSchwarzPickV225
import JacobsthalFormal.ZetaContourBoundV224

/-! Sharpened local remainder, all-height 3--4--1 zero-free strip, shifted-contour
bounds (replacing 288 -> 40 and 1216 -> 160), and Theorem 1.4(2): parametric
variable-center zero-multiplicity and subconvex zero-free strip transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

def zetaLocalRemainderCoefficientSharp : ℝ := 40 + (5/4:ℝ) / Real.log (6/5)

def zetaLocalErrorBudgetSharp (t : ℝ) : ℝ :=
  1 + zetaLocalRemainderCoefficientSharp * Real.log (2*(1+3*(|t|+3)*(|t|+4)))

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
      zetaLocalRemainderCoefficientSharp * Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have h := (zetaLocalAnalyticRemainder_norm_reduction t hz).trans
    (add_le_add (zetaReflectedFunction_logDerivative_bound_sharp t hz) le_rfl)
  unfold zetaLocalRemainderCoefficientSharp
  convert h using 1 <;> ring

theorem zetaNegativeLogDerivative_local_error_bound_sharp (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((2:ℂ)+Complex.I*t) 1)
    (hp : z ≠ 1) (hn : riemannZeta z ≠ 0) :
    ‖zetaNegativeLogDerivative z - (1/(z-1) -
      ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
        (zetaZeroMultiplicity a:ℂ)/(z-a))‖ ≤
      zetaLocalRemainderCoefficientSharp * Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  rw [zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp hn, add_sub_cancel_left]
  exact zetaLocalAnalyticRemainder_log_bound_sharp t hz

theorem zetaLocalErrorBudgetSharp_ge_one (t : ℝ) : 1 ≤ zetaLocalErrorBudgetSharp t := by
  have h := mul_pos zetaLocalRemainderCoefficientSharp_pos (zetaLocalLogScale_pos t)
  unfold zetaLocalErrorBudgetSharp
  linarith

theorem zetaLocalErrorBudgetSharp_zero_le (t : ℝ) :
    zetaLocalErrorBudgetSharp 0 ≤ zetaLocalErrorBudgetSharp t := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2*(1+3*(|0|+3)*(|0|+4)))
    (show 2*(1+3*(|0|+3)*(|0|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by
      norm_num
      nlinarith [abs_nonneg t, sq_nonneg |t|])
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    zetaLocalRemainderCoefficientSharp_pos.le)

theorem zetaLocalErrorBudgetSharp_double_le (t : ℝ) :
    zetaLocalErrorBudgetSharp (2*t) ≤ 2 * zetaLocalErrorBudgetSharp t := by
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hpoly : 1+3*(|2*t|+3)*(|2*t|+4) ≤ 4*m := by
    rw [abs_mul]; norm_num; dsimp [m]; nlinarith [abs_nonneg t]
  have hlarge : 2*(1+3*(|2*t|+3)*(|2*t|+4)) ≤ (2*m)^2 := by nlinarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2*(1+3*(|2*t|+3)*(|2*t|+4))) hlarge
  rw [Real.log_pow] at hlog
  have h := mul_le_mul_of_nonneg_left hlog zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  dsimp [m] at h
  nlinarith

theorem zetaLocalErrorBudgetSharp_nearby {u t : ℝ} (hut : |u-t| ≤ 2) :
    zetaLocalErrorBudgetSharp u ≤ 2 * zetaLocalErrorBudgetSharp t := by
  have hu : |u| ≤ |t|+2 := by
    have h := abs_add_le (u-t) t
    rw [sub_add_cancel] at h
    linarith
  let m : ℝ := 1+3*(|t|+3)*(|t|+4)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hu2 : |u|^2 ≤ (|t|+2)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hp : 1+3*(|u|+3)*(|u|+4) ≤ 4*m := by
    dsimp [m]; nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hlarge : 2*(1+3*(|u|+3)*(|u|+4)) ≤ (2*m)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2*(1+3*(|u|+3)*(|u|+4))) hlarge
  rw [Real.log_pow] at hl
  have h := mul_le_mul_of_nonneg_left hl zetaLocalRemainderCoefficientSharp_pos.le
  unfold zetaLocalErrorBudgetSharp
  dsimp [m] at h
  nlinarith

theorem zetaLocalErrorBudgetSharp_mono_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaLocalErrorBudgetSharp u ≤ zetaLocalErrorBudgetSharp t := by
  have hp : (|u|+3)*(|u|+4) ≤ (|t|+3)*(|t|+4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2*(1+3*(|u|+3)*(|u|+4)))
    (show 2*(1+3*(|u|+3)*(|u|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by nlinarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl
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

/-- Parametric 3--4--1 zero-free strip transfer: any scale Phi >= 1 satisfying
local right-half-plane expansion bounds on (1, 1 + eta] excludes zeros within
width 1 / (1000 * Phi(t)) of Re(s) = 1 at heights |t| >= 1/8. -/
theorem zeta_ne_zero_subconvex_transfer {Φ : ℝ → ℝ} {η β t : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hΦ1 : 1 ≤ Φ t) (hΦ0 : Φ 0 ≤ Φ t) (hΦ2 : Φ (2*t) ≤ 2 * Φ t)
    (hscale : 1 / (100 * Φ t) ≤ η)
    (hb0 : ∀ σ, 1 < σ → σ ≤ 1 + η →
      (zetaNegativeLogDerivative (σ:ℂ)).re ≤ 1/(σ-1) + Φ 0)
    (hb2 : ∀ σ, 1 < σ → σ ≤ 1 + η →
      (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*(2*t))).re ≤
        (1/(((σ:ℂ)+Complex.I*(2*t))-1)).re + Φ (2*t))
    (hb1 : ∀ σ, 1 < σ → σ ≤ 1 + η → riemannZeta ((β:ℂ)+Complex.I*t) = 0 →
      (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
        (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) + Φ t)
    (ht : (1/8:ℝ) ≤ |t|) (hstrip : 1 - 1/(1000 * Φ t) ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) :
    riemannZeta ((β:ℂ)+Complex.I*t) ≠ 0 := by
  intro hz
  let A : ℝ := Φ t
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hΦ1
  let d : ℝ := 1 / (100 * A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdmul : d * (100 * A) = 1 := div_mul_cancel₀ _ (by positivity)
  have hσ : 1 < 1 + d := by linarith
  have hση : 1 + d ≤ 1 + η := by dsimp [d, A]; linarith
  have hzero := hb0 (1 + d) hσ hση
  rw [show (1 + d) - 1 = d by ring] at hzero
  have hone := hb1 (1 + d) hσ hση hz
  have htwo := hb2 (1 + d) hσ hση
  have hp1 := zetaPoleTerm_re_le_eight (s := ((1+d:ℝ):ℂ)+Complex.I*t) (by simpa using ht)
  have ht2 : (1/8:ℝ) ≤ |2*t| := by rw [abs_mul]; norm_num; linarith
  have hp2 := zetaPoleTerm_re_le_eight (s := ((1+d:ℝ):ℂ)+Complex.I*(2*t)) (by simpa using ht2)
  have hpos := zetaNegativeLogDerivative_three_four_one hσ t
  push_cast at hzero hone htwo hp1 hp2 hpos
  have hcombined : 0 ≤ 3*(1/d) - 4*(1/(1+d-β)) + 40 + 9*A := by
    change _ ≤ _ - 1/(1+d-β) + A at hone
    linarith only [hzero, hΦ0, hone, htwo, hp1, hp2, hpos, hΦ2]
  have hβ1 : β ≤ 1 := by simpa using zetaZero_re_le_one hz
  have hden : 0 < 1 + d - β := by linarith
  have hwidth : 1 / (1000 * A) = d / 10 := by dsimp [d]; ring
  have hclose : 1 + d - β ≤ 11 * d / 10 := by
    change 1 - 1/(1000*A) ≤ β at hstrip
    rw [hwidth] at hstrip
    linarith
  have hrec : 1000 * A / 11 ≤ 1 / (1 + d - β) := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ 1000 * A / 11)
    nlinarith only [hm, hdmul]
  have hinv : 1 / d = 100 * A := (div_eq_iff hd.ne').mpr (by nlinarith [hdmul])
  rw [hinv] at hcombined
  change 1 ≤ A at hΦ1
  linarith only [hΦ1, hcombined, hrec]

set_option maxHeartbeats 600000 in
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
    (Real.log (2*(1+3*(|t|+3)*(|t|+4))) / Real.log (6/5)) +
    160 * Real.log (2*(1+3*(|t|+3)*(|t|+4)))

theorem zetaPoleRemoved_logDerivative_contour_bound_sharp {s : ℂ}
    (hs : 1 - zetaZeroFreeWidthSharp s.im / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ ≤ zetaContourBoundSharp s.im := by
  let c : ℂ := (2:ℂ)+Complex.I*s.im
  let N : ℝ := zetaDiskZeroCount c (5/4)
  let L : ℝ := Real.log (2*(1+3*(|s.im|+3)*(|s.im|+4)))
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
  have hH := zetaReflectedFunction_logDerivative_bound_extended_sharp s.im hmem
  have hC := reflectedZeroCorrection_outer_bound (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1) houter
  have hcount : N ≤ L / Real.log (6/5) := zetaDiskZeroCount_le s.im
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

/-- Variable center 1 + eta + i*t for Theorem 1.4(2) subconvex growth transfer. -/
def zetaSubconvexCenter (η t : ℝ) : ℂ := ((1 + η : ℝ) : ℂ) + Complex.I * t

theorem zetaPoleRemoved_subconvex_center_lower {η : ℝ} (hη : 0 < η) (t : ℝ) :
    η^2 / (1 + η) ≤ ‖zetaPoleRemoved (zetaSubconvexCenter η t)‖ := by
  let c : ℂ := zetaSubconvexCenter η t
  have hre : c.re = 1 + η := by simp [c, zetaSubconvexCenter]
  have hne : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
    linarith
  have hz := zeta_norm_lower (s := c) (by rw [hre]; linarith)
  rw [hre, show 1 + η - 1 = η by ring] at hz
  have hc : η ≤ ‖c - 1‖ := by
    have h := RCLike.re_le_norm (c - 1)
    change (c - 1).re ≤ ‖c - 1‖ at h
    simpa only [Complex.sub_re, Complex.one_re, hre, show 1 + η - 1 = η by ring] using h
  change η^2 / (1 + η) ≤ ‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved, Function.update_of_ne hne, norm_mul]
  have hm := mul_le_mul hc hz (by positivity : 0 ≤ η / (1 + η)) (norm_nonneg (c - 1))
  exact ( by ring_nf : η^2 / (1 + η) = η * (η / (1 + η)) ) ▸ hm

theorem zetaPoleRemoved_subconvex_center_lower_high {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : 1 ≤ |t|) :
    η / (1 + η) ≤ ‖zetaPoleRemoved (zetaSubconvexCenter η t)‖ := by
  let c : ℂ := zetaSubconvexCenter η t
  have hre : c.re = 1 + η := by simp [c, zetaSubconvexCenter]
  have hne : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
    linarith
  have hz := zeta_norm_lower (s := c) (by rw [hre]; linarith)
  rw [hre, show 1 + η - 1 = η by ring] at hz
  have hc : (1:ℝ) ≤ ‖c - 1‖ := by
    have him : |t| ≤ ‖c - 1‖ := by
      simpa [c, zetaSubconvexCenter] using Complex.abs_im_le_norm (c - 1)
    linarith
  change η / (1 + η) ≤ ‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved, Function.update_of_ne hne, norm_mul]
  have hm := mul_le_mul hc hz (by positivity : 0 ≤ η / (1 + η)) (norm_nonneg (c - 1))
  simpa using hm

/-- Theorem 1.4(2): Parametric critical-strip zero-multiplicity bound at 1 + eta + i*t. -/
theorem zetaSubconvexDiskZeroCount_le {η t R lam Mstar : ℝ}
    (hη : 0 < η) (hR : 0 < R) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hM : ∀ z ∈ sphere (zetaSubconvexCenter η t) R, ‖zetaPoleRemoved z‖ ≤ Mstar) :
    (zetaDiskZeroCount (zetaSubconvexCenter η t) (lam * R) : ℝ) ≤
      Real.log (((1 + η) / η^2) * Mstar) / Real.log (1 / lam) := by
  have hL : 0 < η^2 / (1 + η) := by positivity
  have hlog := entire_disk_zero_count_log zetaPoleRemoved_differentiable
    (zetaDiskZeros (zetaSubconvexCenter η t) (lam * R)) (zetaSubconvexCenter η t)
    (r := lam * R) (R := R) (L := η^2 / (1 + η)) (M := Mstar)
    (mul_pos hlam0 hR) hR hL (zetaPoleRemoved_subconvex_center_lower hη t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1) hM
  have hrat : R / (lam * R) = 1 / lam := by field_simp [hR.ne', hlam0.ne'] <;> ring
  have hMrat : Mstar / (η^2 / (1 + η)) = ((1 + η) / η^2) * Mstar := by
    field_simp [hη.ne', (show 1 + η ≠ 0 by linarith)] <;> ring
  rw [hrat, hMrat] at hlog
  have h1lam : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  exact (le_div_iff₀ (Real.log_pos h1lam)).mpr hlog

theorem zetaSubconvexDiskZeroCount_high_le {η t R lam Mstar : ℝ}
    (hη : 0 < η) (ht : 1 ≤ |t|) (hR : 0 < R) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hM : ∀ z ∈ sphere (zetaSubconvexCenter η t) R, ‖zetaPoleRemoved z‖ ≤ Mstar) :
    (zetaDiskZeroCount (zetaSubconvexCenter η t) (lam * R) : ℝ) ≤
      Real.log (((1 + η) / η) * Mstar) / Real.log (1 / lam) := by
  have hL : 0 < η / (1 + η) := by positivity
  have hlog := entire_disk_zero_count_log zetaPoleRemoved_differentiable
    (zetaDiskZeros (zetaSubconvexCenter η t) (lam * R)) (zetaSubconvexCenter η t)
    (r := lam * R) (R := R) (L := η / (1 + η)) (M := Mstar)
    (mul_pos hlam0 hR) hR hL (zetaPoleRemoved_subconvex_center_lower_high hη ht)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1) hM
  have hrat : R / (lam * R) = 1 / lam := by field_simp [hR.ne', hlam0.ne'] <;> ring
  have hMrat : Mstar / (η / (1 + η)) = ((1 + η) / η) * Mstar := by
    field_simp [hη.ne', (show 1 + η ≠ 0 by linarith)] <;> ring
  rw [hrat, hMrat] at hlog
  have h1lam : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  exact (le_div_iff₀ (Real.log_pos h1lam)).mpr hlog

end
end JacobsthalFormal
