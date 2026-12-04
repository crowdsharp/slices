import BrunTitchmarsh.OriginTransfer
import BrunTitchmarsh.ImprovedEta210

/-! Reusable exact analytic windows and uniform origin-error absorption. -/
namespace BrunTitchmarsh

theorem normalizedJ_from_sqrt_bound {W s a : ℝ} (hW : 1 ≤ W) (hs : 0 < s)
    (hroot : s ≤ Real.sqrt W)
    (ha : a ≤ 2644763933085/1000000000000-(609/32)/s) :
    Real.log W+a ≤ normalizedJ W := by
  have h := jSum_210_improved_normalized_lower hW
  have he : (609/32 : ℝ)/Real.sqrt W ≤ (609/32)/s :=
    div_le_div_of_nonneg_left (by norm_num) hs hroot
  change Real.log W+2644763933085/1000000000000-(609/32)/Real.sqrt W < normalizedJ W at h
  linarith

theorem normalizedUpsilon_from_sqrt_bound {W s u : ℝ} (hW : 0 ≤ W) (hs : 0 < s)
    (hroot : s ≤ Real.sqrt W)
    (hu : (1289/1250 : ℝ)+(35/8)*(11949/10000)/s ≤ u) :
    normalizedUpsilon W ≤ u*W := by
  have h := (abs_le.mp (upsilonSum_210_error_certified hW)).2
  have hsq := Real.sq_sqrt hW
  have hr : s*Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (sub_nonneg.mpr hroot)]
  have hdiv : Real.sqrt W ≤ W/s := (le_div_iff₀ hs).mpr (by nlinarith)
  have hd := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW
  have huW := mul_le_mul_of_nonneg_right hu hW
  have he := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ (35/8)*(11949/10000))
  unfold normalizedUpsilon
  norm_num at hd
  have hid : ((1289/1250 : ℝ)+(35/8)*(11949/10000)/s)*W =
      (1289/125)*W/10+((35/8)*(11949/10000))*(W/s) := by ring
  rw [hid] at huW
  nlinarith

/-- A continuous window uses an exact reciprocal bonus, which may be zero. -/
theorem primeCounting_analytic_window_inputs {W x y a u K C bonus : ℝ}
    (hW : 7 ≤ W) (hx : W ≤ x) (hK : 0 < K) (hy : y=K*W^2)
    (ha : 0 < a) (hC : 0 < C) (hy1 : 1 ≤ y)
    (hJ : Real.log W+a ≤ normalizedJ W) (hU : normalizedUpsilon W ≤ u*W)
    (herror : (106/35 : ℝ)*u^2 ≤ K/2)
    (hbonus : bonus ≤ 1/(2*(Real.log W+a)+1))
    (hshift : Real.log K+C+1 ≤ 2*a+bonus) :
    intervalPrimeCount x y ≤ 2*y/(Real.log y+C) := by
  have hw0 : 0 < W := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hl : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
  have hL : 0 < Real.log W+a := by linarith
  have hD : 0 < Real.log y+C := by
    have := Real.log_nonneg hy1
    linarith
  have hlog : Real.log y=Real.log K+2*Real.log W := by
    rw [hy,Real.log_mul hK.ne' (pow_ne_zero _ hw0.ne'),Real.log_pow]
    norm_num
  have hp := primeCounting_analytic_transfer hW hx hy0 hL hJ hU
  have hn : 0 ≤ W^2/(Real.log W+a)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp' : intervalPrimeCount x y ≤ y/(Real.log W+a)+y/(2*(Real.log W+a)^2) := by
    apply hp.trans
    calc
      _ = y/(Real.log W+a)+((106/35 : ℝ)*u^2)*(W^2/(Real.log W+a)^2) := by
        rw [div_pow]; ring
      _ ≤ y/(Real.log W+a)+(K/2)*(W^2/(Real.log W+a)^2) :=
        add_le_add_left (mul_le_mul_of_nonneg_right herror hn) _
      _ = _ := by rw [hy]; rw [div_mul_eq_div_div]; ring
  apply optimized_denominator_with_bonus hy0 hL hD _ hp'
  linarith

noncomputable def analyticWindowLevel (K y : ℝ) : ℝ := Real.sqrt (y/K)

theorem analyticWindowLevel_relation {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) :
    y=K*(analyticWindowLevel K y)^2 := by
  unfold analyticWindowLevel
  rw [Real.sq_sqrt (div_nonneg hy hK.le)]
  field_simp

theorem analyticWindowLevel_le_half_sqrt {K y : ℝ} (hK : 4 ≤ K) (hy : 0 ≤ y) :
    analyticWindowLevel K y ≤ Real.sqrt y/2 := by
  unfold analyticWindowLevel
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have he : y/K ≤ y/4 := div_le_div_of_nonneg_left hy (by norm_num) hK
    have hs := Real.sq_sqrt hy
    nlinarith

theorem primeCounting_window_origin_transfer {K x y C : ℝ} (hK : 4 ≤ K) (hy : 0 ≤ y)
    (hf : ∀ t : ℝ, analyticWindowLevel K y ≤ t →
      intervalPrimeCount t y ≤ 2*y/(Real.log y+C)) :
    intervalPrimeCount x y ≤ 2*y/(Real.log y+C)+analyticWindowLevel K y := by
  have hW : 0 ≤ analyticWindowLevel K y := Real.sqrt_nonneg _
  by_cases hx : analyticWindowLevel K y ≤ x
  · exact (hf x hx).trans (le_add_of_nonneg_right hW)
  · exact (intervalPrimeCount_le_shifted hW (le_of_not_ge hx) hy).trans
      (add_le_add_right (hf _ le_rfl) _)

theorem log_add_three_le_fourth_root_44 {y : ℝ} (hy : 17592186044416 ≤ y) :
    Real.log y+3 ≤ Real.sqrt (Real.sqrt y)/60 := by
  have hy0 : 0 ≤ y := by linarith
  have hs : (4194304 : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hr : (2048 : ℝ) ≤ Real.sqrt (Real.sqrt y) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hrpos : 0 < Real.sqrt (Real.sqrt y) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt y)/2048 by positivity)
  have h2048 : Real.log (2048 : ℝ)=11*Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 11
    norm_num at h
    exact h
  rw [Real.log_div hrpos.ne' (by norm_num),Real.log_sqrt (Real.sqrt_nonneg y),
    Real.log_sqrt hy0,h2048] at hlog
  have ht := log_two_upper
  linarith

/-- A shift margin of 0.0001 absorbs the origin error above 2^44. -/
theorem analytic_window_origin_error_absorbed {y W C D : ℝ}
    (hy : 17592186044416 ≤ y) (hW : W ≤ Real.sqrt y/2)
    (hD : 0 < D) (hgap : D+1/10000 ≤ C) (hC : C ≤ 3) :
    2*y/(Real.log y+C)+W < 2*y/(Real.log y+D) := by
  have hy0 : 0 ≤ y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hd : 0 < Real.log y+D := by linarith
  have hc : 0 < Real.log y+C := by linarith
  have hprod0 := mul_pos hd hc
  have hr := log_add_three_le_fourth_root_44 hy
  have hprod : (Real.log y+D)*(Real.log y+C) ≤ Real.sqrt y/3600 := by
    have hs := Real.sq_sqrt (Real.sqrt_nonneg y)
    have hr0 := Real.sqrt_nonneg (Real.sqrt y)
    have hp : (Real.log y+D)*(Real.log y+C) ≤ (Real.log y+3)^2 := by
      have h1 := mul_le_mul (show Real.log y+D ≤ Real.log y+3 by linarith)
        (show Real.log y+C ≤ Real.log y+3 by linarith) hc.le (by linarith : 0 ≤ Real.log y+3)
      nlinarith
    have hsq : (Real.log y+3)^2 ≤ Real.sqrt y/3600 := by nlinarith
    exact hp.trans hsq
  have hs := Real.sq_sqrt hy0
  have he : W*((Real.log y+D)*(Real.log y+C)) ≤ y/7200 := by
    have h := mul_le_mul hW hprod hprod0.le (by positivity : 0 ≤ Real.sqrt y/2)
    nlinarith
  have hmargin : y/5000 ≤ 2*y*(C-D) := by
    nlinarith [mul_nonneg hy0 (show 0 ≤ C-D-1/10000 by linarith)]
  have hsmall : W < (2*y*(C-D))/((Real.log y+D)*(Real.log y+C)) := by
    apply (lt_div_iff₀ hprod0).mpr
    linarith
  have hid : 2*y/(Real.log y+D)-2*y/(Real.log y+C) =
      (2*y*(C-D))/((Real.log y+D)*(Real.log y+C)) := by field_simp; ring
  linarith

theorem primeCounting_window_all_origins {K x y C D : ℝ}
    (hK : 4 ≤ K) (hy : 17592186044416 ≤ y) (hD : 0 < D)
    (hgap : D+1/10000 ≤ C) (hC : C ≤ 3)
    (hf : ∀ t : ℝ, analyticWindowLevel K y ≤ t →
      intervalPrimeCount t y ≤ 2*y/(Real.log y+C)) :
    intervalPrimeCount x y < 2*y/(Real.log y+D) :=
  (primeCounting_window_origin_transfer hK (by linarith) hf).trans_lt
    (analytic_window_origin_error_absorbed hy
      (analyticWindowLevel_le_half_sqrt hK (by linarith)) hD hgap hC)

end BrunTitchmarsh
