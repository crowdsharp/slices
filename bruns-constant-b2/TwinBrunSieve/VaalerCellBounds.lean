import TwinBrunSieve.VaalerInitialCell

/-! Endpoint boxes for every positive-frequency cell. The factorization uses
only the proved monotonicity of J and J'/v, without an ordering premise for J'. -/
namespace TwinBrunSieve
open Set MeasureTheory

noncomputable def vaalerCellLower (_a b L U qL : ℝ) : ℝ :=
  qL*(U+b*(1-L)/(1-b))
noncomputable def vaalerCellUpper (a _b L U qU : ℝ) : ℝ :=
  qU*(L+a*(1-U)/(1-a))

/-- Profile bounds throughout a closed cell follow from its two endpoints. -/
theorem vaalerJhatCore_cell_bounds {a b v : ℝ}
    (ha : 0 < a) (hav : a ≤ v) (hvb : v ≤ b) (hb : b ≤ 1/2) :
    vaalerJhatCore b ≤ vaalerJhatCore v ∧ vaalerJhatCore v ≤ vaalerJhatCore a := by
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha,by linarith⟩
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  exact ⟨vaalerJhatCore_strictAntiOn.antitoneOn hv' hb' hvb,
    vaalerJhatCore_strictAntiOn.antitoneOn ha' hv' hav⟩

/-- Input boxes may be rational; only their endpoint enclosure is required. -/
theorem vaalerFoldedFactor_cell_box {a b v L U : ℝ}
    (ha : 0 < a) (hav : a ≤ v) (hvb : v ≤ b) (hb : b ≤ 1/2)
    (hL : 0 ≤ L) (hLj : L ≤ vaalerJhatCore b)
    (hjU : vaalerJhatCore a ≤ U) (hU : U ≤ 1) :
    L+a*(1-U)/(1-a) ≤ vaalerFoldedFactor v ∧
      vaalerFoldedFactor v ≤ U+b*(1-L)/(1-b) := by
  have hJ := vaalerJhatCore_cell_bounds ha hav hvb hb
  have hl : L ≤ vaalerJhatCore v := hLj.trans hJ.1
  have hu : vaalerJhatCore v ≤ U := hJ.2.trans hjU
  have hda : 0 < 1-a := by linarith
  have hdv : 0 < 1-v := by linarith
  have hdb : 0 < 1-b := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hb0 : 0 ≤ b := by linarith
  have htlo : a/(1-a) ≤ v/(1-v) := div_le_div₀ hv0 hav hdv (by linarith)
  have hthi : v/(1-v) ≤ b/(1-b) := div_le_div₀ hb0 hvb hdb (by linarith)
  have hmlo := mul_le_mul htlo (sub_le_sub_left hu 1)
    (sub_nonneg.mpr hU) (div_nonneg hv0 hdv.le)
  have hmhi := mul_le_mul hthi (sub_le_sub_left hl 1)
    (sub_nonneg.mpr (hu.trans hU)) (div_nonneg hb0 hdb.le)
  unfold vaalerFoldedFactor
  constructor
  · simpa only [div_mul_eq_mul_div] using add_le_add hl hmlo
  · simpa only [div_mul_eq_mul_div] using add_le_add hu hmhi

/-- Pointwise enclosure from signed ratio boxes and unsigned profile boxes. -/
theorem vaalerFoldedIntegrand_cell_box {a b v L U qL qU : ℝ}
    (ha : 0 < a) (hav : a ≤ v) (hvb : v ≤ b) (hb : b ≤ 1/2)
    (hL : 0 ≤ L) (hLj : L ≤ vaalerJhatCore b)
    (hjU : vaalerJhatCore a ≤ U) (hU : U ≤ 1)
    (hqL : qL ≤ vaalerJhatSlope a/a) (hqU : vaalerJhatSlope b/b ≤ qU)
    (hqU0 : qU ≤ 0) :
    vaalerCellLower a b L U qL ≤ vaalerFoldedIntegrand v ∧
      vaalerFoldedIntegrand v ≤ vaalerCellUpper a b L U qU := by
  have ha' : a ∈ Ioc (0 : ℝ) (1/2) := ⟨ha,by linarith⟩
  have hv' : v ∈ Ioc (0 : ℝ) (1/2) := ⟨by linarith,by linarith⟩
  have hb' : b ∈ Ioc (0 : ℝ) (1/2) := ⟨by linarith,hb⟩
  have hl := hqL.trans (vaalerJhatSlope_div_strictMonoOn.monotoneOn ha' hv' hav)
  have hu := (vaalerJhatSlope_div_strictMonoOn.monotoneOn hv' hb' hvb).trans hqU
  have hl0 : qL ≤ 0 := hl.trans (hu.trans hqU0)
  have hf := vaalerFoldedFactor_cell_box ha hav hvb hb hL hLj hjU hU
  have hf0 : 0 ≤ vaalerFoldedFactor v := le_trans (by norm_num) (vaalerFoldedFactor_bounds hv').1
  rw [vaalerFoldedIntegrand_eq_ratio_factor ⟨hv'.1,by linarith [hv'.2]⟩]
  constructor
  · exact (mul_le_mul_of_nonpos_left hf.2 hl0).trans (mul_le_mul_of_nonneg_right hl hf0)
  · exact (mul_le_mul_of_nonneg_right hu hf0).trans (mul_le_mul_of_nonpos_left hf.1 hqU0)

/-- Whole-interval integrability restricts to any ordered subinterval of [0,1]. -/
theorem vaalerFoldedIntegrand_subintervalIntegrable {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable vaalerFoldedIntegrand volume a b := by
  apply vaalerFoldedIntegrand_full_intervalIntegrable.mono_set
  rw [uIcc_of_le hab,uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact fun _ hv => ⟨ha.trans hv.1,hv.2.trans hb⟩

/-- Closed cell pointwise bounds integrate with the actual nonnegative width. -/
theorem vaalerCell_integral_box {a b L U qL qU : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hL : 0 ≤ L) (hLj : L ≤ vaalerJhatCore b)
    (hjU : vaalerJhatCore a ≤ U) (hU : U ≤ 1)
    (hqL : qL ≤ vaalerJhatSlope a/a) (hqU : vaalerJhatSlope b/b ≤ qU)
    (hqU0 : qU ≤ 0) :
    (b-a)*vaalerCellLower a b L U qL ≤ (∫ v in a..b, vaalerFoldedIntegrand v) ∧
      (∫ v in a..b, vaalerFoldedIntegrand v) ≤ (b-a)*vaalerCellUpper a b L U qU := by
  have hi := vaalerFoldedIntegrand_subintervalIntegrable ha.le hab (by linarith : b ≤ 1)
  have hbox := fun v (hv : v ∈ Ioo a b) =>
    vaalerFoldedIntegrand_cell_box ha hv.1.le hv.2.le hb hL hLj hjU hU hqL hqU hqU0
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => vaalerCellLower a b L U qL) volume a b)
      hi (fun v hv => (hbox v hv).1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => vaalerCellUpper a b L U qU) volume a b)
      (fun v hv => (hbox v hv).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

/-- Exact endpoint values give an unconditional enclosure for each cell. -/
theorem vaalerCell_integral_endpoint_bounds {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (b-a)*vaalerCellLower a b (vaalerJhatCore b) (vaalerJhatCore a) (vaalerJhatSlope a/a)
      ≤ (∫ v in a..b, vaalerFoldedIntegrand v) ∧
    (∫ v in a..b, vaalerFoldedIntegrand v) ≤
      (b-a)*vaalerCellUpper a b (vaalerJhatCore b) (vaalerJhatCore a) (vaalerJhatSlope b/b) := by
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha,by linarith⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  exact vaalerCell_integral_box ha hab hb (vaalerJhatCore_mem_Ioo hb').1.le le_rfl le_rfl
    (vaalerJhatCore_mem_Ioo ha').2.le le_rfl le_rfl
    (div_neg_of_neg_of_pos (vaalerJhatSlope_neg hb') hb'.1).le

end TwinBrunSieve
