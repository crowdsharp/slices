import Subcubic.SelbergUpsilonGlobal

/-! The exact weight mass and uniform numerical remainder of Lemma 4.6.
Identification of these weights as quadratic minimizers is a separate result. -/
namespace Subcubic
open scoped BigOperators

theorem oddSelbergWeight_abs_sum_lt_079 {W : ℝ} (hW : 9 ≤ W) :
    (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|) <
      (79/100:ℝ)*W/oddSelbergDenominator W := by
  rw [oddSelbergWeight_abs_sum (by linarith)]
  have hJ : 0 < oddSelbergDenominator W := by
    have := oddSelbergDenominator_one_le (by linarith : 1 ≤ W)
    linarith
  exact div_lt_div_of_pos_right (oddSelbergUpsilon_lt_079 hW) hJ

theorem oddSelbergWeight_remainder_lt_6241 {W : ℝ} (hW : 9 ≤ W) :
    (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 <
      (6241/10000:ℝ)*W^2/(oddSelbergDenominator W)^2 := by
  have h := oddSelbergWeight_abs_sum_lt_079 hW
  have hs : 0 ≤ ∑ d ∈ oddRadicals W, |oddSelbergWeight W d| :=
    Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have hb : 0 ≤ (79/100:ℝ)*W/oddSelbergDenominator W := hs.trans h.le
  have hsq := (sq_lt_sq₀ hs hb).mpr h
  convert hsq using 1 <;> ring

theorem oddSelbergWeight_sqrt_remainder_lt_6241 {D : ℝ} (hD : 81 ≤ D) :
    (∑ d ∈ oddRadicals (Real.sqrt D), |oddSelbergWeight (Real.sqrt D) d|)^2 <
      (6241/10000:ℝ)*D/(oddSelbergDenominator (Real.sqrt D))^2 := by
  have hD0 : 0 ≤ D := by linarith
  have hroot : 9 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD0).mpr (by nlinarith)
  have h := oddSelbergWeight_remainder_lt_6241 hroot
  rwa [Real.sq_sqrt hD0] at h

theorem oddSelbergWeight_sqrt_remainder_le_6241 {D : ℝ} (hD : 81 ≤ D) :
    (∑ d ∈ oddRadicals (Real.sqrt D), |oddSelbergWeight (Real.sqrt D) d|)^2 ≤
      (6241/10000:ℝ)*D/(oddSelbergDenominator (Real.sqrt D))^2 :=
  (oddSelbergWeight_sqrt_remainder_lt_6241 hD).le

end Subcubic
