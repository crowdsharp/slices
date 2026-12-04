import Subcubic.Wheel210FiniteCells

/-! The finite branches hold for every real W, not only integer W. -/
namespace Subcubic.Wheel210
open Finite

theorem fullSelbergDenominator_lower_finite_234 {W : ℝ} (hlo : 15 ≤ W) (hhi : W ≤ 121) :
    Real.log W + (117/50 : ℝ) < (35/8 : ℝ)*fullSelbergDenominator W := by
  by_cases h1 : W ≤ 17
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_01
      (by linarith) (by norm_num; linarith) (by norm_num; exact h1))
  by_cases h2 : W ≤ 22
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_02
      (by linarith) (by norm_num; linarith) (by norm_num; exact h2))
  by_cases h3 : W ≤ 28
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_03
      (by linarith) (by norm_num; linarith) (by norm_num; exact h3))
  by_cases h4 : W ≤ 34
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_04
      (by linarith) (by norm_num; linarith) (by norm_num; exact h4))
  by_cases h5 : W ≤ 47
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_05
      (by linarith) (by norm_num; linarith) (by norm_num; exact h5))
  by_cases h6 : W ≤ 72
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_06
      (by linarith) (by norm_num; linarith) (by norm_num; exact h6))
  by_cases h7 : W ≤ 103
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_07
      (by linarith) (by norm_num; linarith) (by norm_num; exact h7))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_08
    (by linarith) (by norm_num; linarith) (by norm_num; exact hhi))

theorem fullSelbergDenominator_lower_finite_249 {W : ℝ} (hlo : 121 ≤ W) (hhi : W ≤ 4200) :
    Real.log W + (249/100 : ℝ) < (35/8 : ℝ)*fullSelbergDenominator W := by
  by_cases h9 : W ≤ 143
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_09
      (by linarith) (by norm_num; linarith) (by norm_num; exact h9))
  by_cases h10 : W ≤ 170
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_10
      (by linarith) (by norm_num; linarith) (by norm_num; exact h10))
  by_cases h11 : W ≤ 194
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_11
      (by linarith) (by norm_num; linarith) (by norm_num; exact h11))
  by_cases h12 : W ≤ 222
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_12
      (by linarith) (by norm_num; linarith) (by norm_num; exact h12))
  by_cases h13 : W ≤ 244
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_13
      (by linarith) (by norm_num; linarith) (by norm_num; exact h13))
  by_cases h14 : W ≤ 284
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_14
      (by linarith) (by norm_num; linarith) (by norm_num; exact h14))
  by_cases h15 : W ≤ 337
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_15
      (by linarith) (by norm_num; linarith) (by norm_num; exact h15))
  by_cases h16 : W ≤ 388
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_16
      (by linarith) (by norm_num; linarith) (by norm_num; exact h16))
  by_cases h17 : W ≤ 434
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_17
      (by linarith) (by norm_num; linarith) (by norm_num; exact h17))
  by_cases h18 : W ≤ 482
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_18
      (by linarith) (by norm_num; linarith) (by norm_num; exact h18))
  by_cases h19 : W ≤ 562
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_19
      (by linarith) (by norm_num; linarith) (by norm_num; exact h19))
  by_cases h20 : W ≤ 646
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_20
      (by linarith) (by norm_num; linarith) (by norm_num; exact h20))
  by_cases h21 : W ≤ 742
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_21
      (by linarith) (by norm_num; linarith) (by norm_num; exact h21))
  by_cases h22 : W ≤ 854
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_22
      (by linarith) (by norm_num; linarith) (by norm_num; exact h22))
  by_cases h23 : W ≤ 959
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_23
      (by linarith) (by norm_num; linarith) (by norm_num; exact h23))
  by_cases h24 : W ≤ 1120
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_24
      (by linarith) (by norm_num; linarith) (by norm_num; exact h24))
  by_cases h25 : W ≤ 1308
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_25
      (by linarith) (by norm_num; linarith) (by norm_num; exact h25))
  by_cases h26 : W ≤ 1534
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_26
      (by linarith) (by norm_num; linarith) (by norm_num; exact h26))
  by_cases h27 : W ≤ 1768
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_27
      (by linarith) (by norm_num; linarith) (by norm_num; exact h27))
  by_cases h28 : W ≤ 1984
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_28
      (by linarith) (by norm_num; linarith) (by norm_num; exact h28))
  by_cases h29 : W ≤ 2319
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_29
      (by linarith) (by norm_num; linarith) (by norm_num; exact h29))
  by_cases h30 : W ≤ 2694
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_30
      (by linarith) (by norm_num; linarith) (by norm_num; exact h30))
  by_cases h31 : W ≤ 3137
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_31
      (by linarith) (by norm_num; linarith) (by norm_num; exact h31))
  by_cases h32 : W ≤ 3601
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_32
      (by linarith) (by norm_num; linarith) (by norm_num; exact h32))
  by_cases h33 : W ≤ 4026
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_33
      (by linarith) (by norm_num; linarith) (by norm_num; exact h33))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (wheel_lower_cell cell_34
    (by linarith) (by norm_num; linarith) (by norm_num; exact hhi))

end Subcubic.Wheel210
