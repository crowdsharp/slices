import JacobsthalFormal.PrimeCountingExplicitV227

/-! Standalone elementary refinement of the offset logarithmic integral.
No sieve estimate enters this module. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

/-- Split an absolutely bounded integral at an arbitrary intermediate point. -/
theorem abs_intervalIntegral_le_split_constants {f : ℝ → ℝ} {a b c A B : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : IntervalIntegrable f volume a c)
    (hA : ∀ t ∈ Icc a b, |f t| ≤ A) (hB : ∀ t ∈ Icc b c, |f t| ≤ B) :
    |∫ t in a..c, f t| ≤ A * (b-a) + B * (c-b) := by
  have hf1 : IntervalIntegrable f volume a b := hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc le_rfl hbc)
  have hf2 : IntervalIntegrable f volume b c := hf.mono_set (by
    rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc hab le_rfl)
  have hi1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := b) (C := A) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using hA t ⟨ht.1.le, ht.2⟩)
  have hi2 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := b) (b := c) (C := B) (by
      intro t ht
      rw [uIoc_of_le hbc] at ht
      simpa only [Real.norm_eq_abs] using hB t ⟨ht.1.le, ht.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hi1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbc)] at hi2
  rw [← integral_add_adjacent_intervals hf1 hf2]
  exact (abs_add_le _ _).trans (add_le_add hi1 hi2)

private theorem exp_four_ge_sixteen : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
  have he := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at he
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (show (2 : ℝ) ≤ Real.exp 1 by linarith) 4
  norm_num at h ⊢
  exact h

/-- Elementary exponential-series majorant for later split-integral bounds. -/
theorem log_sq_le_eight_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x)^2 ≤ 8 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hp := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 2
  rw [Real.exp_half, Real.exp_log hx0, div_pow] at hp
  norm_num [Nat.factorial] at hp
  linarith

theorem log_fourth_le_384_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x)^4 ≤ 384 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hp := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 4
  rw [Real.exp_half, Real.exp_log hx0, div_pow] at hp
  norm_num [Nat.factorial] at hp
  linarith

/-- The manuscript's improved coefficient 21, proved without Brun--Titchmarsh. -/
theorem offsetLogIntegral_sub_x_div_log_bound_21 {x : ℝ}
    (hx : (Real.exp 1)^4 ≤ x) :
    |offsetLogIntegral x - x / Real.log x| ≤ 21*x/(Real.log x)^2 := by
  have hx16 : 16 ≤ x := exp_four_ge_sixteen.trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hs2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsx : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl2lo := sharpLogTwo_sound.1
  have hl2hi := sharpLogTwo_sound.2
  norm_num [sharpLogTwo, sharpLogEightFifths, sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths, NIV.add, ivScale] at hl2lo hl2hi
  have hc : ContinuousOn (fun t : ℝ => 1 / (Real.log t)^2) (uIcc (2 : ℝ) x) := by
    rw [uIcc_of_le hx2]
    exact continuousOn_const.div
      ((Real.continuousOn_log.mono (fun t ht => by show t ≠ 0; linarith [ht.1])).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hint := abs_intervalIntegral_le_split_constants hs2 hsx hc.intervalIntegrable
    (A := 1/(Real.log 2)^2) (B := 4/(Real.log x)^2)
    (by
      intro t ht
      have hlt := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht.1
      have htlog : 0 < Real.log t := by linarith
      rw [abs_of_pos (by positivity : 0 < 1/(Real.log t)^2)]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hl2.le hlt 2))
    (by
      intro t ht
      have hlt : Real.log x/2 ≤ Real.log t := by
        rw [← Real.log_sqrt hx0.le]
        exact Real.log_le_log hs0 ht.1
      have htlog : 0 < Real.log t := by linarith
      rw [abs_of_pos (by positivity : 0 < 1/(Real.log t)^2)]
      calc
        1/(Real.log t)^2 ≤ 1/(Real.log x/2)^2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by positivity) hlt 2)
        _ = 4/(Real.log x)^2 := by ring)
  have hibp := offsetLogIntegral_eq_ibp hx2
  have htri : |offsetLogIntegral x - x/Real.log x| ≤
      2/Real.log 2 + |∫ t in (2 : ℝ)..x, 1/(Real.log t)^2| := by
    rw [hibp, show x/Real.log x - 2/Real.log 2 +
      (∫ t in (2 : ℝ)..x, 1/(Real.log t)^2) - x/Real.log x =
      -(2/Real.log 2) + (∫ t in (2 : ℝ)..x, 1/(Real.log t)^2) by ring]
    have h := abs_add_le (-(2/Real.log 2)) (∫ t in (2 : ℝ)..x, 1/(Real.log t)^2)
    simpa only [abs_neg, abs_of_pos (by positivity : 0 < 2/Real.log (2 : ℝ))] using h
  have hcancel : 2/Real.log 2 + (1/(Real.log 2)^2)*(Real.sqrt x-2) ≤
      Real.sqrt x/(Real.log 2)^2 := by
    rw [show 2/Real.log 2 + (1/(Real.log 2)^2)*(Real.sqrt x-2) =
      (2*Real.log 2 + Real.sqrt x-2)/(Real.log 2)^2 by field_simp [hl2.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hbig : (4/(Real.log x)^2)*(x-Real.sqrt x) ≤ 4*x/(Real.log x)^2 := by
    have h := mul_le_mul_of_nonneg_left (show x-Real.sqrt x ≤ x by linarith)
      (show 0 ≤ 4/(Real.log x)^2 by positivity)
    exact h.trans_eq (by ring)
  have hsmall : Real.sqrt x/(Real.log 2)^2 ≤
      (8/(Real.log 2)^2)*x/(Real.log x)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlx)).mpr
    have h := mul_le_mul_of_nonneg_left (log_sq_le_eight_sqrt hx1)
      (show 0 ≤ Real.sqrt x/(Real.log 2)^2 by positivity)
    convert h using 1 <;> field_simp [hl2.ne'] <;> nlinarith [Real.sq_sqrt hx0.le]
  have hcoef : (8/(Real.log 2)^2) + 4 ≤ 21 := by
    have h : (8 : ℝ) ≤ 17*(Real.log 2)^2 := by nlinarith
    have hd := (div_le_iff₀ (sq_pos_of_pos hl2)).mpr h
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ x/(Real.log x)^2 by positivity)
  have hf : (8/(Real.log 2)^2)*x/(Real.log x)^2 + 4*x/(Real.log x)^2 ≤
      21*x/(Real.log x)^2 := by convert hfinal using 1 <;> ring
  linarith


/-- Unconditional refinement preserving the original sieve-independent proof. -/
theorem primeCountingReal_pnt_explicit_21 {x : ℝ} (hx : (Real.exp 1) ^ 4 ≤ x) :
    |primeCountingReal x * Real.log x / x - 1| ≤
      21 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 := by
  have he_lo := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at he_lo
  have hx0 : 0 < x := by linarith [exp_four_ge_sixteen]
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos (Real.exp_pos 1) 4) hx
    rwa [Real.log_pow, Real.log_exp, mul_one] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have h1 := primeCountingReal_sub_offsetLogIntegral_bound hx
  have h2 := offsetLogIntegral_sub_x_div_log_bound_21 hx
  have hsum : |primeCountingReal x - x / Real.log x| ≤
      21 * x / (Real.log x) ^ 2 +
        11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    rw [show primeCountingReal x - x / Real.log x =
        (primeCountingReal x - offsetLogIntegral x) +
        (offsetLogIntegral x - x / Real.log x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_right hsum (div_pos hlogx_pos hx0).le
  have hlhs : |primeCountingReal x - x / Real.log x| * (Real.log x / x) =
      |primeCountingReal x * Real.log x / x - 1| := by
    rw [← abs_of_pos (div_pos hlogx_pos hx0), ← abs_mul]
    congr 1
    field_simp [hx0.ne', hlogx_pos.ne'] <;> ring
  have hrhs : (21 * x / (Real.log x) ^ 2 +
      11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4) * (Real.log x / x) =
      21 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 := by
    field_simp [hx0.ne', hlogx_pos.ne'] <;> ring
  rwa [hlhs, hrhs] at hmul

end
end JacobsthalFormal
