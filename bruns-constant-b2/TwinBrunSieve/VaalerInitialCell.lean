import TwinBrunSieve.VaalerRatioMonotonicity

/-! Quantitative bounds for the first integration cell. The lower bound is
stronger than the supplied generator's initial-cell lower bound. -/
namespace TwinBrunSieve
open Set MeasureTheory

noncomputable def vaalerFoldedFactor (v : ℝ) : ℝ :=
  vaalerJhatCore v+v*(1-vaalerJhatCore v)/(1-v)

theorem vaalerFoldedIntegrand_eq_ratio_factor {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerFoldedIntegrand v = (vaalerJhatSlope v/v)*vaalerFoldedFactor v := by
  have hv0 := ne_of_gt hv.1
  have hv1 := ne_of_gt (sub_pos.mpr hv.2)
  unfold vaalerFoldedIntegrand vaalerFoldedFactor
  field_simp [hv0, hv1]
  ring_nf
  simp

theorem vaalerFoldedFactor_bounds {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    1/2 ≤ vaalerFoldedFactor v ∧ vaalerFoldedFactor v ≤ 1 := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hj := vaalerJhatCore_mem_Ioo hv'
  have hd : 0 < 1-v := sub_pos.mpr hv'.2
  have hterm : 0 ≤ v*(1-vaalerJhatCore v)/(1-v) :=
    div_nonneg (mul_nonneg hv.1.le (sub_nonneg.mpr hj.2.le)) hd.le
  have hhalf : 1/2 ≤ vaalerJhatCore v := by
    have h := vaalerJhatCore_strictAntiOn.antitoneOn hv'
      (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1) hv.2
    simpa only [vaalerJhatCore_half] using h
  unfold vaalerFoldedFactor
  constructor
  · linarith
  · have h : v*(1-vaalerJhatCore v)/(1-v) ≤ 1-vaalerJhatCore v := by
      apply (div_le_iff₀ hd).mpr
      have hm := mul_le_mul_of_nonneg_right (show v ≤ 1-v by linarith [hv.2])
        (sub_nonneg.mpr hj.2.le)
      nlinarith [hm]
    linarith

/-- The whole folded integrand has the same lower bound as its endpoint limit. -/
theorem vaalerFoldedIntegrand_lower_half {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    -2*Real.pi^2/3 ≤ vaalerFoldedIntegrand v := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hq : vaalerJhatSlope v/v ≤ 0 := (div_neg_of_neg_of_pos (vaalerJhatSlope_neg hv') hv.1).le
  rw [vaalerFoldedIntegrand_eq_ratio_factor hv']
  calc
    _ ≤ vaalerJhatSlope v/v := vaalerJhatSlope_div_lower hv
    _ ≤ _ := by simpa using mul_le_mul_of_nonpos_left (vaalerFoldedFactor_bounds hv).2 hq

/-- The derivative ratio at the quarter point can be evaluated exactly. -/
theorem vaalerJhatSlope_div_quarter :
    vaalerJhatSlope (1/4)/(1/4) = 4+2*Real.pi-3*Real.pi^2/2 := by
  have hsq : (Real.sqrt (2 : ℝ)/2)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hq : (Real.sqrt (2 : ℝ)/2)/(Real.sqrt (2 : ℝ)/2) = 1 := div_self (by positivity)
  simp only [vaalerJhatSlope, show Real.pi*(1/4) = Real.pi/4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four, hsq, hq]
  ring

theorem vaalerJhatSlope_div_quarter_lt_neg_four : vaalerJhatSlope (1/4)/(1/4) < -4 := by
  rw [vaalerJhatSlope_div_quarter]
  have hl := Real.pi_gt_d2
  have hu := Real.pi_lt_d2
  nlinarith [sq_nonneg (Real.pi-(314/100 : ℝ))]

/-- The -4 upper bound is valid through one quarter, not through one half. -/
theorem vaalerJhatSlope_div_le_neg_four_quarter {v : ℝ} (hv : v ∈ Ioc 0 (1/4)) :
    vaalerJhatSlope v/v ≤ -4 := by
  have h := vaalerJhatSlope_div_strictMonoOn.monotoneOn
    (show v ∈ Ioc (0 : ℝ) (1/2) by constructor <;> linarith [hv.1,hv.2])
    (by norm_num : (1/4 : ℝ) ∈ Ioc 0 (1/2)) hv.2
  exact h.trans vaalerJhatSlope_div_quarter_lt_neg_four.le

theorem vaalerFoldedIntegrand_upper_quarter {v : ℝ} (hv : v ∈ Ioc 0 (1/4)) :
    vaalerFoldedIntegrand v ≤ -2 := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hvhalf : v ∈ Ioc (0 : ℝ) (1/2) := ⟨hv.1,by linarith [hv.2]⟩
  have hq : vaalerJhatSlope v/v ≤ 0 := (div_neg_of_neg_of_pos (vaalerJhatSlope_neg hv') hv.1).le
  rw [vaalerFoldedIntegrand_eq_ratio_factor hv']
  calc
    _ ≤ (vaalerJhatSlope v/v)*(1/2) :=
      mul_le_mul_of_nonpos_left (vaalerFoldedFactor_bounds hvhalf).1 hq
    _ ≤ (-4 : ℝ)*(1/2) := mul_le_mul_of_nonneg_right
      (vaalerJhatSlope_div_le_neg_four_quarter hv) (by norm_num)
    _ = -2 := by ring

/-- Quantitative first-cell enclosure, valid for every 0<=h<=1/4. -/
theorem vaalerInitialCell_integral_bounds {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/4) :
    (-2*Real.pi^2/3)*h ≤ (∫ v in (0 : ℝ)..h, vaalerFoldedIntegrand v) ∧
      (∫ v in (0 : ℝ)..h, vaalerFoldedIntegrand v) ≤ -2*h := by
  have hg : IntervalIntegrable vaalerFoldedIntegrand volume 0 h := by
    apply vaalerFoldedIntegrand_full_intervalIntegrable.mono_set
    rw [uIcc_of_le h0, uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    intro v hv
    exact ⟨hv.1,by linarith [hv.2]⟩
  constructor
  · have ht := intervalIntegral.integral_mono_on_of_le_Ioo h0
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -2*Real.pi^2/3) volume 0 h) hg
      (fun v hv => vaalerFoldedIntegrand_lower_half ⟨hv.1,by linarith [hv.2]⟩)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht
    convert ht using 1
    ring
  · have ht := intervalIntegral.integral_mono_on_of_le_Ioo h0 hg
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-2 : ℝ)) volume 0 h)
      (fun v hv => vaalerFoldedIntegrand_upper_quarter ⟨hv.1,by linarith [hv.2]⟩)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using ht

/-- The initial cell used by the supplied 10,000-step folded quadrature. -/
theorem vaalerInitialCell_mesh_bounds :
    -Real.pi^2/30000 ≤ (∫ v in (0 : ℝ)..(1/20000 : ℝ), vaalerFoldedIntegrand v) ∧
      (∫ v in (0 : ℝ)..(1/20000 : ℝ), vaalerFoldedIntegrand v) ≤ -1/10000 := by
  have h := vaalerInitialCell_integral_bounds (by norm_num : (0 : ℝ) ≤ 1/20000)
    (by norm_num : (1/20000 : ℝ) ≤ 1/4)
  constructor <;> nlinarith [h.1,h.2]

/-- Recover the generator's weaker lower endpoint without any numerical premise. -/
theorem vaalerInitialCell_generator_bounds {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/4) :
    (-2*Real.pi^2/3)*h*(1+h) ≤ (∫ v in (0 : ℝ)..h, vaalerFoldedIntegrand v) ∧
      (∫ v in (0 : ℝ)..h, vaalerFoldedIntegrand v) ≤ -2*h := by
  have hb := vaalerInitialCell_integral_bounds h0 hh
  refine ⟨?_,hb.2⟩
  have hn : (-2*Real.pi^2/3)*h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) h0
  have hm := mul_nonpos_of_nonpos_of_nonneg hn h0
  nlinarith [hb.1,hm]

/-- A sound slope enclosure for a mesh cell, without assuming slope monotonicity. -/
theorem vaalerJhatSlope_cell_bounds {a b v : ℝ}
    (ha : 0 < a) (hav : a ≤ v) (hvb : v ≤ b) (hb : b ≤ 1/2) :
    b*(vaalerJhatSlope a/a) ≤ vaalerJhatSlope v ∧
      vaalerJhatSlope v ≤ a*(vaalerJhatSlope b/b) := by
  have ha' : a ∈ Ioc (0 : ℝ) (1/2) := ⟨ha,hav.trans (hvb.trans hb)⟩
  have hv' : v ∈ Ioc (0 : ℝ) (1/2) := ⟨ha.trans_le hav,hvb.trans hb⟩
  have hb' : b ∈ Ioc (0 : ℝ) (1/2) := ⟨(ha.trans_le hav).trans_le hvb,hb⟩
  have hqa := vaalerJhatSlope_div_strictMonoOn.monotoneOn ha' hv' hav
  have hqb := vaalerJhatSlope_div_strictMonoOn.monotoneOn hv' hb' hvb
  have hna : vaalerJhatSlope a/a ≤ 0 :=
    (div_neg_of_neg_of_pos (vaalerJhatSlope_neg ⟨ha,by linarith [ha'.2]⟩) ha).le
  have hnb : vaalerJhatSlope b/b ≤ 0 :=
    (div_neg_of_neg_of_pos (vaalerJhatSlope_neg ⟨hb'.1,by linarith⟩) hb'.1).le
  have he : v*(vaalerJhatSlope v/v) = vaalerJhatSlope v :=
    mul_div_cancel₀ _ (ne_of_gt hv'.1)
  constructor
  · calc
      _ ≤ v*(vaalerJhatSlope a/a) := mul_le_mul_of_nonpos_right hvb hna
      _ ≤ v*(vaalerJhatSlope v/v) := mul_le_mul_of_nonneg_left hqa hv'.1.le
      _ = _ := he
  · calc
      _ = v*(vaalerJhatSlope v/v) := he.symm
      _ ≤ v*(vaalerJhatSlope b/b) := mul_le_mul_of_nonneg_left hqb hv'.1.le
      _ ≤ _ := mul_le_mul_of_nonpos_right hav hnb

end TwinBrunSieve
