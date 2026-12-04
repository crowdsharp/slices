import BrunTitchmarsh.GlobalSharpObstruction

/-! Strict lower-endpoint transfer, including the case B=2*l. -/
namespace BrunTitchmarsh

theorem constantCountShift_strict {B l y : ℝ} (hB : 0 < B) (hl : 0 < l)
    (hy : l < y) (hreg : B ≤ 2 * l) :
    2 * l / B - Real.log l < 2 * y / B - Real.log y := by
  have hyp : 0 < y := hl.trans hy
  have hr : 1 < y / l := (one_lt_div hl).mpr hy
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hyp hl) (ne_of_gt hr)
  rw [Real.log_div hyp.ne' hl.ne'] at hlog
  have hm := mul_lt_mul_of_pos_right hlog hl
  have hcancel : y / l * l = y := div_mul_cancel₀ y hl.ne'
  have hgap : 0 < y - l := by linarith
  have hdiv : (y - l) / l ≤ 2 * (y - l) / B := by
    apply (div_le_div_iff₀ hl hB).mpr
    nlinarith
  have hlog' : Real.log y - Real.log l < (y - l) / l :=
    (lt_div_iff₀ hl).mpr (by nlinarith)
  have hid : 2 * (y - l) / B = 2 * y / B - 2 * l / B := by ring
  linarith

theorem primeCounting_constant_cell {x y l B C : ℝ}
    (hB : 0 < B) (hl : 0 < l) (hy : l < y) (hreg : B ≤ 2 * l)
    (hP : intervalPrimeCount x y ≤ B) (hC : C ≤ 2 * l / B - Real.log l)
    (hD : 0 < Real.log y + C) :
    intervalPrimeCount x y < 2 * y / (Real.log y + C) := by
  have hs := constantCountShift_strict hB hl hy hreg
  have hm := (lt_div_iff₀ hB).mp (show Real.log y + C < 2 * y / B by linarith)
  have hb : B < 2 * y / (Real.log y + C) := (lt_div_iff₀ hD).mpr (by nlinarith)
  exact hP.trans_lt hb

theorem ceil_cell_lower {y : ℝ} (hy : 1 < y) : (⌈y⌉₊ : ℝ) - 1 < y := by
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
  linarith

theorem ceil_cell_index {y : ℝ} {N : ℕ} (hy : 1 < y) (hN : y ≤ N) :
    2 ≤ ⌈y⌉₊ ∧ ⌈y⌉₊ ≤ N := by
  constructor
  · have h := Nat.le_ceil y
    have : (1 : ℝ) < ⌈y⌉₊ := lt_of_lt_of_le hy h
    exact_mod_cast this
  · exact Nat.ceil_le.mpr hN

end BrunTitchmarsh
