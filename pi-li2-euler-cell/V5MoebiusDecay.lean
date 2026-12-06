import V5MoebiusContour
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal.V5Transfer.EnvelopeTransfer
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
    have h := mul_le_mul_of_nonneg_left (moebiusEnvelope_exp_le hu2)
      zetaLocalRemainderCoefficientSharp_pos.le
    unfold zetaLocalErrorBudgetSharp zetaContourLinearConstantSharp
    nlinarith only [h, hu]
  have hQ_exp : zetaContourBoundSharp (Real.exp u) ≤ zetaContourQuadraticConstantSharp * u^2 := by
    let L : ℝ := moebiusEnvelope (Real.exp u)
    have hL : L ≤ bMoeb * u := moebiusEnvelope_exp_le hu2
    have hLn : 0 ≤ L := (moebiusEnvelope_pos (Real.exp u)).le
    have hCn := zetaContourLinearConstantSharp_ge_one
    have hBn := bMoeb_pos
    have hd : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
    have h1 : 4000 * zetaLocalErrorBudgetSharp (Real.exp u) + 4 ≤
        (4000 * zetaContourLinearConstantSharp + 4) * u := by nlinarith only [hA_exp, hu]
    have h2 : L / Real.log (6/5) ≤ bMoeb * u / Real.log (6/5) :=
      div_le_div_of_nonneg_right hL hd.le
    have hm := mul_le_mul h1 h2 (div_nonneg hLn hd.le) (by positivity)
    have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u - 1)]
    have h3 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 160 * bMoeb by positivity)
    have h4 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ 160 by norm_num)
    change (4000 * zetaLocalErrorBudgetSharp (Real.exp u) + 4) * (L / Real.log (6/5)) + 160 * L ≤ _
    calc
      _ ≤ (4000 * zetaContourLinearConstantSharp + 4) * u * (bMoeb * u / Real.log (6/5)) +
          160 * bMoeb * u^2 := add_le_add hm (by nlinarith only [h3, h4])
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
end JacobsthalFormal.V5Transfer.EnvelopeTransfer
