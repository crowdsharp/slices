import Pass66Energy

namespace TwinBrunSieve.Certificate67
open Set MeasureTheory
open Certificate48 Certificate49 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60 Certificate65 Certificate66

noncomputable def savedMass (k x : ℝ) :=
  ∫ v in (0 : ℝ)..x, squareCorrectionSlope v*(1-Real.sin (k*v))

private theorem slope_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    IntervalIntegrable squareCorrectionSlope volume a b := by
  apply squareCorrectionSlope_integrable_left.mono_set
  rw [uIcc_of_le hab,uIcc_of_le (by norm_num)]
  exact Icc_subset_Icc ha hb

private theorem saved_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (k : ℝ) :
    IntervalIntegrable (fun v => squareCorrectionSlope v*(1-Real.sin (k*v))) volume a b :=
  (slope_int ha hab hb).mul_continuousOn (by fun_prop)

theorem saved_step {k a b w d A B s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hw : 0 ≤ w) (hg : ∀ v ∈ Icc a b, w ≤ 1-Real.sin (k*v))
    (hA : squareCorrection a ≤ A) (hB : B ≤ squareCorrection b)
    (hd : d ≤ savedMass k a) (hs : s ≤ d+w*(B-A)) : s ≤ savedMass k b := by
  have hi := slope_int ha hab hb
  have h := intervalIntegral.integral_mono_on hab (hi.const_mul w) (saved_int ha hab hb k) (by
    intro v hv
    change w*squareCorrectionSlope v ≤ squareCorrectionSlope v*(1-Real.sin (k*v))
    rw [mul_comm w]
    exact mul_le_mul_of_nonneg_left (hg v hv)
      (squareCorrectionSlope_nonneg ⟨ha.trans hv.1,by linarith [hv.2]⟩))
  rw [intervalIntegral.integral_const_mul] at h
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (squareCorrection_continuousOn.mono (Icc_subset_Icc ha (by linarith : b ≤ 1)))
    (fun v hv => squareCorrection_hasDerivAt (v := v) ⟨by linarith [hv.1],by linarith [hv.2]⟩) hi
  rw [eq] at h
  unfold savedMass at hd ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (saved_int le_rfl ha (hab.trans hb) k) (saved_int ha hab hb k)]
  linarith only [hd,hs,h,mul_le_mul_of_nonneg_left (sub_le_sub hB hA) hw]

theorem slope_sine_saved (k : ℝ) :
    (∫ v in (0 : ℝ)..1, squareCorrectionSlope v * Real.sin (k*v)) ≤
      2*Real.pi^2/3-2-savedMass k (1/2) + 2*(∫ v in (1/2 : ℝ)..1, Real.sin (k*v)) := by
  have hs : Continuous (fun v : ℝ => Real.sin (k*v)) := by fun_prop
  have hl := squareCorrectionSlope_integrable_left
  have hr := squareCorrectionSlope_integrable_right
  have hls := hl.mul_continuousOn hs.continuousOn
  have hrs := hr.mul_continuousOn hs.continuousOn
  have hi := hs.intervalIntegrable (μ := volume) (1/2) 1
  have hc := hi.const_mul (2 : ℝ)
  have hu : savedMass k (1/2) = (∫ v in (0:ℝ)..(1/2), squareCorrectionSlope v) -
      (∫ v in (0:ℝ)..(1/2), squareCorrectionSlope v*Real.sin (k*v)) := by
    unfold savedMass
    simp_rw [mul_sub,mul_one]
    exact intervalIntegral.integral_sub hl hls
  have hv := intervalIntegral.integral_mono_on (by norm_num : (1/2 : ℝ) ≤ 1) hrs
    ((hr.add hc).sub (intervalIntegrable_const (c := (2 : ℝ)))) (fun v hv => by
      change squareCorrectionSlope v * Real.sin (k*v) ≤ squareCorrectionSlope v + 2*Real.sin (k*v) - 2
      nlinarith only [mul_nonneg (sub_nonneg.mpr (squareCorrectionSlope_ge_two_right hv))
        (sub_nonneg.mpr (Real.sin_le_one (k*v)))])
  rw [intervalIntegral.integral_sub (hr.add hc) intervalIntegrable_const,
    intervalIntegral.integral_add hr hc,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hv
  simp only [smul_eq_mul] at hv
  have hm := squareCorrectionSlope_integral
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr] at hm
  rw [← intervalIntegral.integral_add_adjacent_intervals hls hrs]
  linarith only [hu,hv,hm]

/-- The boundary cosine at one cancels against the inverse-cube tail. -/
theorem negative_cosine_saved {k : ℝ} (hk : 0 < k) :
    -(∫ v : ℝ, correctionExtension v * Real.cos (k*v)) ≤ (2*Real.pi^2/3-2-savedMass k (1/2))/k+4/k^2 := by
  have hi : k*(∫ v in (1/2 : ℝ)..1, Real.sin (k*v)) = Real.cos (k/2)-Real.cos k := by
    rw [intervalIntegral.integral_comp_mul_left _ hk.ne',integral_sin]
    simp only [mul_one,smul_eq_mul]
    rw [show k*(1/2)=k/2 by ring]
    field_simp
  have hc := correctionExtension_cosine_derivative_identity k
  have ht := inverse_cube_sine_identity k
  have hr := (abs_le.mp (inverse_fourth_cosine_integral_abs_le k)).1
  have hb := mul_le_mul_of_nonneg_left (slope_sine_saved k) hk.le
  apply (le_of_mul_le_mul_left (a := k^2) ?_ (sq_pos_of_pos hk))
  rw [show k^2*((2*Real.pi^2/3-2-savedMass k (1/2))/k+4/k^2) = k*(2*Real.pi^2/3-2-savedMass k (1/2))+4 by field_simp; ring]
  nlinarith only [hb,hi,ht,hr,Real.cos_le_one (k/2),congrArg (fun t : ℝ => k*t) hc]

theorem kernel_defect_saved {l : ℝ} (hl : 0 < l) :
    (2*kernelEnergy l-l)-(vaalerEnergyConstant-4/3) ≤
    ((2*Real.pi^2/3-2-savedMass (2*Real.pi*l) (1/2))/(2*Real.pi^3))/l+(1/Real.pi^4)/l^2 := by
  have h := mul_le_mul_of_nonneg_left (negative_cosine_saved (show 0 < 2*Real.pi*l by positivity))
    (show 0 ≤ 1/Real.pi^2 by positivity)
  rw [kernelEnergy_cosine_correction hl.le]
  convert h using 1 <;> ring

end TwinBrunSieve.Certificate67
