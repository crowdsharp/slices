import BrunTitchmarsh.ModerateWheelBounds
import BrunTitchmarsh.ModerateOriginClosure
import BrunTitchmarsh.SharpGlobalBounds
import BrunTitchmarsh.OriginErrorAbsorption

/-! Stronger moderate-length conclusions, with every remaining range restriction explicit. -/
namespace BrunTitchmarsh

theorem primeEffectiveShift_gt_of_bound_large_shift {x y C : ℝ} (hy : 1 < y)
    (hC0 : 0 ≤ C) (hCy : C ≤ y + 1)
    (hbound : intervalPrimeCount x y < 2 * y / (Real.log y + C)) :
    C < primeEffectiveShift x y := by
  by_cases hp : intervalPrimeCount x y ≤ 1
  · unfold primeEffectiveShift
    rw [max_eq_left hp, div_one]
    have hlog := Real.log_lt_sub_one_of_pos (by linarith : 0 < y) (ne_of_gt hy)
    linarith
  · have hp1 : 1 < intervalPrimeCount x y := lt_of_not_ge hp
    have hp0 : 0 < intervalPrimeCount x y := by linarith
    have hD : 0 < Real.log y + C := by have := Real.log_pos hy; linarith
    have hm := (lt_div_iff₀ hD).mp hbound
    have hr : Real.log y + C < 2 * y / intervalPrimeCount x y :=
      (lt_div_iff₀ hp0).mpr (by nlinarith)
    unfold primeEffectiveShift
    rw [max_eq_right hp1.le]
    linarith

theorem primeCounting_24225_to_14000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 14000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases h200 : y ≤ 200
  · exact primeCounting_24225_50_200 hx hy h200
  by_cases h1500 : y ≤ 1500
  · exact primeCounting_24225_cell_200_1500 hx (by linarith) h1500
  by_cases h5000 : y ≤ 5000
  · exact primeCounting_24225_cell_1500_5000 hx (by linarith) h5000
  by_cases h10000 : y ≤ 10000
  · exact primeCounting_24225_cell_5000_10000 hx (by linarith) h10000
  exact primeCounting_24225_cell_10000_14000 hx (by linarith) hyu

theorem primeCounting_24225_to_26000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  by_cases h14 : y ≤ 14000
  · exact primeCounting_24225_to_14000 hx hy h14
  by_cases h20 : y ≤ 20000
  · exact primeCounting_24225_cell_14000_20000 (by linarith) h20
  exact primeCounting_24225_cell_20000_26000 (by linarith) hyu

theorem primeEffectiveShift_24225_to_26000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 26000) : (969 / 400 : ℝ) < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound_large_shift (by linarith) (by norm_num) (by linarith)
    (primeCounting_24225_to_26000 hx hy hyu)

theorem primeCounting_242_to_800000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  by_cases h26 : y ≤ 26000
  · apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (121 / 50 : ℝ) ≤ 969 / 400)
      (primeCounting_24225_to_26000 hx hy h26)
    have hl := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith
  exact primeCounting_finite_bridge_800000000 (by linarith) hyu

theorem primeCounting_2315_50_to_800000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (463 / 200 : ℝ) ≤ 121 / 50)
    (primeCounting_242_to_800000000 hx hy hyu)
  have hl := Real.log_nonneg (by linarith : 1 ≤ y)
  linarith

theorem primeCounting_shifted_2315_to_800000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  by_cases h50 : y ≤ 50
  · exact primeCounting_shifted_2315_small hx hy h50
  exact primeCounting_2315_50_to_800000000 (by linarith) (by linarith) hyu

theorem primeCounting_shifted13_2315_to_800000000 {x y : ℝ} (hx : 13 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) :=
  primeCounting_shifted_2315_to_800000000 (by linarith) hy hyu

theorem primeCounting_shifted_2315_verified_ranges {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hRange : y ≤ 800000000 ∨ 162000000000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200) := by
  rcases hRange with hfinite | hanalytic
  · exact primeCounting_shifted_2315_to_800000000 hx hy hfinite
  · apply primeCounting_weaken_shift (by linarith) _ (by norm_num : (463 / 200 : ℝ) ≤ 121 / 50)
      (primeCounting_analytic_all_origins hanalytic)
    have hl := Real.log_nonneg (by linarith : 1 ≤ y)
    linarith

theorem primeCounting_242_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hRange : y ≤ 800000000 ∨ 162000000000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  rcases hRange with hfinite | hanalytic
  · exact primeCounting_242_to_800000000 hx hy hfinite
  · exact primeCounting_analytic_all_origins hanalytic

theorem primeCounting_sub_242_to_800000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 800000000) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 121 / 50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using primeCounting_242_to_800000000 hx hy hyu

theorem primeInterval_card_242_to_800000000 {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hyu : y ≤ 800000000) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 121 / 50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_242_to_800000000 hx hy hyu

theorem primeCounting_sub_shifted_2315_to_800000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 800000000) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 463 / 200) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using
    primeCounting_shifted_2315_to_800000000 hx hy hyu

theorem primeInterval_card_shifted_2315_to_800000000 {x y : ℝ} (hx : 5 ≤ x)
    (hy : 12 < y) (hyu : y ≤ 800000000) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 463 / 200) := by
  rw [primeInterval_card_eq_primeCounting_sub (by linarith) (by linarith)]
  exact primeCounting_shifted_2315_to_800000000 hx hy hyu

end BrunTitchmarsh
