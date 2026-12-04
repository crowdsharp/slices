import Subcubic.UpsilonFiniteCells

/-! The finite branch of Lemma 4.6 for every real cutoff in [9,3722]. -/
namespace Subcubic
open UpsilonFinite

theorem finite_upsilon_nat_079 {n : ℕ} (hlo : 9 ≤ n) (hhi : n ≤ 3722) :
    oddSelbergUpsilon (n:ℝ) < (79/100:ℝ)*n := by
  by_cases h1 : n ≤ 12
  · exact cell_1 (by omega) h1
  by_cases h2 : n ≤ 14
  · exact cell_2 (by omega) h2
  by_cases h3 : n ≤ 16
  · exact cell_3 (by omega) h3
  by_cases h4 : n ≤ 18
  · exact cell_4 (by omega) h4
  by_cases h5 : n ≤ 20
  · exact cell_5 (by omega) h5
  by_cases h6 : n ≤ 22
  · exact cell_6 (by omega) h6
  by_cases h7 : n ≤ 28
  · exact cell_7 (by omega) h7
  by_cases h8 : n ≤ 34
  · exact cell_8 (by omega) h8
  by_cases h9 : n ≤ 40
  · exact cell_9 (by omega) h9
  by_cases h10 : n ≤ 50
  · exact cell_10 (by omega) h10
  by_cases h11 : n ≤ 64
  · exact cell_11 (by omega) h11
  by_cases h12 : n ≤ 84
  · exact cell_12 (by omega) h12
  by_cases h13 : n ≤ 104
  · exact cell_13 (by omega) h13
  by_cases h14 : n ≤ 132
  · exact cell_14 (by omega) h14
  by_cases h15 : n ≤ 172
  · exact cell_15 (by omega) h15
  by_cases h16 : n ≤ 220
  · exact cell_16 (by omega) h16
  by_cases h17 : n ≤ 282
  · exact cell_17 (by omega) h17
  by_cases h18 : n ≤ 364
  · exact cell_18 (by omega) h18
  by_cases h19 : n ≤ 464
  · exact cell_19 (by omega) h19
  by_cases h20 : n ≤ 600
  · exact cell_20 (by omega) h20
  by_cases h21 : n ≤ 772
  · exact cell_21 (by omega) h21
  by_cases h22 : n ≤ 1004
  · exact cell_22 (by omega) h22
  by_cases h23 : n ≤ 1298
  · exact cell_23 (by omega) h23
  by_cases h24 : n ≤ 1676
  · exact cell_24 (by omega) h24
  by_cases h25 : n ≤ 2170
  · exact cell_25 (by omega) h25
  by_cases h26 : n ≤ 2826
  · exact cell_26 (by omega) h26
  by_cases h27 : n ≤ 3664
  · exact cell_27 (by omega) h27
  exact cell_28 (by omega) hhi

theorem finite_upsilon_079 {W : ℝ} (hlo : 9 ≤ W) (hhi : W ≤ 3722) :
    oddSelbergUpsilon W < (79/100:ℝ)*W := by
  have hW0 : 0 ≤ W := by linarith
  have hl : 9 ≤ ⌊W⌋₊ := Nat.le_floor (by exact_mod_cast hlo)
  have hh : ⌊W⌋₊ ≤ 3722 := by exact_mod_cast (Nat.floor_le hW0).trans hhi
  have h := finite_upsilon_nat_079 hl hh
  rw [oddSelbergUpsilon_floor]
  exact h.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hW0) (by norm_num))

end Subcubic
