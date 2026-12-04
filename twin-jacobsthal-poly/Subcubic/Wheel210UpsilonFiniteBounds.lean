import Subcubic.Wheel210UpsilonFiniteCells

/-! The finite branch of Lemma 4.6 for every real cutoff in [13,2500]. -/
namespace Subcubic.Wheel210
open UpsilonFinite

theorem wheel_finite_upsilon_nat_03 {n : ℕ} (hlo : 13 ≤ n) (hhi : n ≤ 2500) :
    selbergUpsilon (n:ℝ) < (3/10:ℝ)*n := by
  by_cases h1 : n ≤ 16
  · exact cell_1 (by omega) h1
  by_cases h2 : n ≤ 18
  · exact cell_2 (by omega) h2
  by_cases h3 : n ≤ 22
  · exact cell_3 (by omega) h3
  by_cases h4 : n ≤ 28
  · exact cell_4 (by omega) h4
  by_cases h5 : n ≤ 30
  · exact cell_5 (by omega) h5
  by_cases h6 : n ≤ 36
  · exact cell_6 (by omega) h6
  by_cases h7 : n ≤ 42
  · exact cell_7 (by omega) h7
  by_cases h8 : n ≤ 46
  · exact cell_8 (by omega) h8
  by_cases h9 : n ≤ 58
  · exact cell_9 (by omega) h9
  by_cases h10 : n ≤ 70
  · exact cell_10 (by omega) h10
  by_cases h11 : n ≤ 88
  · exact cell_11 (by omega) h11
  by_cases h12 : n ≤ 108
  · exact cell_12 (by omega) h12
  by_cases h13 : n ≤ 142
  · exact cell_13 (by omega) h13
  by_cases h14 : n ≤ 186
  · exact cell_14 (by omega) h14
  by_cases h15 : n ≤ 240
  · exact cell_15 (by omega) h15
  by_cases h16 : n ≤ 312
  · exact cell_16 (by omega) h16
  by_cases h17 : n ≤ 402
  · exact cell_17 (by omega) h17
  by_cases h18 : n ≤ 516
  · exact cell_18 (by omega) h18
  by_cases h19 : n ≤ 658
  · exact cell_19 (by omega) h19
  by_cases h20 : n ≤ 828
  · exact cell_20 (by omega) h20
  by_cases h21 : n ≤ 1050
  · exact cell_21 (by omega) h21
  by_cases h22 : n ≤ 1320
  · exact cell_22 (by omega) h22
  by_cases h23 : n ≤ 1668
  · exact cell_23 (by omega) h23
  by_cases h24 : n ≤ 2118
  · exact cell_24 (by omega) h24
  exact cell_25 (by omega) hhi

theorem wheel_finite_upsilon_03 {W : ℝ} (hlo : 13 ≤ W) (hhi : W ≤ 2500) :
    selbergUpsilon W < (3/10:ℝ)*W := by
  have hW0 : 0 ≤ W := by linarith
  have hl : 13 ≤ ⌊W⌋₊ := Nat.le_floor (by exact_mod_cast hlo)
  have hh : ⌊W⌋₊ ≤ 2500 := by exact_mod_cast (Nat.floor_le hW0).trans hhi
  have h := wheel_finite_upsilon_nat_03 hl hh
  rw [wheelUpsilon_floor]
  exact h.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hW0) (by norm_num))

end Subcubic.Wheel210
