import Subcubic.SelbergFiniteCells

/-! The finite branch of Lemma 4.5, for every real cutoff, and its
square-root consequence. The infinite tail remains a separate obligation. -/
namespace Subcubic
open SelbergFinite

theorem finite_selberg_303 {W : ℝ} (hlo : 19 ≤ W) (hhi : W ≤ 3722) :
    (303/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  by_cases h5 : W ≤ 23
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_5 (by linarith) (by norm_num; linarith) (by norm_num; exact h5))
  by_cases h6 : W ≤ 30
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_6 (by linarith) (by norm_num; linarith) (by norm_num; exact h6))
  by_cases h7 : W ≤ 33
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_7 (by linarith) (by norm_num; linarith) (by norm_num; exact h7))
  by_cases h8 : W ≤ 39
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_8 (by linarith) (by norm_num; linarith) (by norm_num; exact h8))
  by_cases h9 : W ≤ 48
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_9 (by linarith) (by norm_num; linarith) (by norm_num; exact h9))
  by_cases h10 : W ≤ 56
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_10 (by linarith) (by norm_num; linarith) (by norm_num; exact h10))
  by_cases h11 : W ≤ 65
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_11 (by linarith) (by norm_num; linarith) (by norm_num; exact h11))
  by_cases h12 : W ≤ 77
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_12 (by linarith) (by norm_num; linarith) (by norm_num; exact h12))
  by_cases h13 : W ≤ 91
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_13 (by linarith) (by norm_num; linarith) (by norm_num; exact h13))
  by_cases h14 : W ≤ 107
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_14 (by linarith) (by norm_num; linarith) (by norm_num; exact h14))
  by_cases h15 : W ≤ 129
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_15 (by linarith) (by norm_num; linarith) (by norm_num; exact h15))
  by_cases h16 : W ≤ 153
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_16 (by linarith) (by norm_num; linarith) (by norm_num; exact h16))
  by_cases h17 : W ≤ 177
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_17 (by linarith) (by norm_num; linarith) (by norm_num; exact h17))
  by_cases h18 : W ≤ 204
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_18 (by linarith) (by norm_num; linarith) (by norm_num; exact h18))
  by_cases h19 : W ≤ 238
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_19 (by linarith) (by norm_num; linarith) (by norm_num; exact h19))
  by_cases h20 : W ≤ 283
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_20 (by linarith) (by norm_num; linarith) (by norm_num; exact h20))
  by_cases h21 : W ≤ 334
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_21 (by linarith) (by norm_num; linarith) (by norm_num; exact h21))
  by_cases h22 : W ≤ 394
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_22 (by linarith) (by norm_num; linarith) (by norm_num; exact h22))
  by_cases h23 : W ≤ 461
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_23 (by linarith) (by norm_num; linarith) (by norm_num; exact h23))
  by_cases h24 : W ≤ 545
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_24 (by linarith) (by norm_num; linarith) (by norm_num; exact h24))
  by_cases h25 : W ≤ 640
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_25 (by linarith) (by norm_num; linarith) (by norm_num; exact h25))
  by_cases h26 : W ≤ 748
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_26 (by linarith) (by norm_num; linarith) (by norm_num; exact h26))
  by_cases h27 : W ≤ 882
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_27 (by linarith) (by norm_num; linarith) (by norm_num; exact h27))
  by_cases h28 : W ≤ 1031
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_28 (by linarith) (by norm_num; linarith) (by norm_num; exact h28))
  by_cases h29 : W ≤ 1209
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_29 (by linarith) (by norm_num; linarith) (by norm_num; exact h29))
  by_cases h30 : W ≤ 1425
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_30 (by linarith) (by norm_num; linarith) (by norm_num; exact h30))
  by_cases h31 : W ≤ 1682
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_31 (by linarith) (by norm_num; linarith) (by norm_num; exact h31))
  by_cases h32 : W ≤ 1985
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_32 (by linarith) (by norm_num; linarith) (by norm_num; exact h32))
  by_cases h33 : W ≤ 2337
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_33 (by linarith) (by norm_num; linarith) (by norm_num; exact h33))
  by_cases h34 : W ≤ 2752
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_34 (by linarith) (by norm_num; linarith) (by norm_num; exact h34))
  by_cases h35 : W ≤ 3238
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_35 (by linarith) (by norm_num; linarith) (by norm_num; exact h35))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_36 (by linarith) (by norm_num; linarith) (by norm_num; exact hhi))

theorem finite_selberg_287_small {W : ℝ} (hlo : 9 ≤ W) (hhi : W ≤ 19) :
    (287/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  by_cases h1 : W ≤ 11
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_1 (by linarith) (by norm_num; linarith) (by norm_num; exact h1))
  by_cases h2 : W ≤ 13
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_2 (by linarith) (by norm_num; linarith) (by norm_num; exact h2))
  by_cases h3 : W ≤ 15
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_3 (by linarith) (by norm_num; linarith) (by norm_num; exact h3))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (selberg_cell_of_certificate cell_4 (by linarith) (by norm_num; linarith) (by norm_num; exact hhi))

theorem finite_selberg_287 {W : ℝ} (hlo : 9 ≤ W) (hhi : W ≤ 3722) :
    (287/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  by_cases h : W ≤ 19
  · exact finite_selberg_287_small hlo h
  · have hh := finite_selberg_303 (by linarith : 19≤W) hhi
    linarith

theorem finite_selberg_sqrt_287 {D : ℝ} (hlo : 81 ≤ D) (hhi : D ≤ 3722^2) :
    Real.log D+(287/100:ℝ) < 4*oddSelbergDenominator (Real.sqrt D) := by
  have hD : 0<D := by linarith
  have hrlo : 9 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD.le).mpr (by nlinarith)
  have hrhi : Real.sqrt D ≤ 3722 := (Real.sqrt_le_left (by norm_num)).mpr hhi
  have h := finite_selberg_287 hrlo hrhi
  rw [Real.log_sqrt hD.le] at h
  linarith

theorem finite_selberg_sqrt_303 {D : ℝ} (hlo : 361 ≤ D) (hhi : D ≤ 3722^2) :
    Real.log D+(303/100:ℝ) < 4*oddSelbergDenominator (Real.sqrt D) := by
  have hD : 0<D := by linarith
  have hrlo : 19 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD.le).mpr (by nlinarith)
  have hrhi : Real.sqrt D ≤ 3722 := (Real.sqrt_le_left (by norm_num)).mpr hhi
  have h := finite_selberg_303 hrlo hrhi
  rw [Real.log_sqrt hD.le] at h
  linarith

end Subcubic
