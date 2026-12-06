import BrunTitchmarsh.WheelSquareTail

/-! The sharper large-X squarefree envelope used by the manuscript's fixed
40,000 cutoff. Both density factors and the real-cutoff tail are retained. -/
namespace BrunTitchmarsh
open Finset

theorem squarefreeCount_finite_error_density {M : ℕ} {B X : ℝ} (hX : 0 ≤ X)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) :
    |squarefreeCount M X - density M * X *
      (∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, wheelMoebius M b / (b : ℝ) ^ 2)| ≤
        B * realCount M (Real.sqrt X) := by
  have heq : squarefreeCount M X - density M * X *
      (∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, wheelMoebius M b / (b : ℝ) ^ 2) =
        ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊,
          wheelMoebius M b * realError M (X / (b : ℝ) ^ 2) := by
    rw [squarefreeCount_inclusion_exclusion_unrestricted M hX, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold realError
    ring
  rw [heq]
  calc
    _ ≤ ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊,
        |wheelMoebius M b * realError M (X / (b : ℝ) ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, (unitIndicator M b : ℝ) * B := by
      apply sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul (abs_wheelMoebius_le_indicator M b)
        (hE _ (div_nonneg hX (sq_nonneg _))) (abs_nonneg _)
        (by exact_mod_cast indicator_nonneg M b)
    _ = _ := by rw [← sum_mul, sum_indicator_Icc]; simp [realCount, mul_comm]

/-- The manuscript's analytic squarefree estimate, valid for every X>0. -/
theorem squarefreeCount_error_sharp {M : ℕ} (hM : M ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) {X : ℝ} (hX : 0 < X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B * density M + density M ^ 2) * Real.sqrt X + B ^ 2 + 2 * density M * B := by
  let N := ⌊Real.sqrt X⌋₊
  let S := ∑ b ∈ Icc 1 N, wheelMoebius M b / (b : ℝ) ^ 2
  let T := ∑' k : ℕ, wheelMoebius M (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
  have hS : S = ∑ b ∈ range (N + 1), wheelMoebius M b / (b : ℝ) ^ 2 := by
    dsimp [S]
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
    simp
  have hsplit : S + T = ∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2 := by
    rw [hS]
    exact (wheelMoebius_div_sq_summable M).sum_add_tsum_nat_add (N + 1)
  have hmean : squarefreeDensity M = density M * (S + T) := by
    rw [hsplit, density_mul_wheelMoebius_sum hM]
  have hfinite : |squarefreeCount M X - density M * X * S| ≤
      B * realCount M (Real.sqrt X) := squarefreeCount_finite_error_density hX.le hE
  have ht : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have htail : |T| ≤ density M / Real.sqrt X + 2 * B / (Real.sqrt X) ^ 2 :=
    wheelMoebius_abs_tail_of_discrepancy hB hE ht
  have hc : realCount M (Real.sqrt X) ≤ density M * Real.sqrt X + B := by
    have h := (abs_le.mp (hE _ ht.le)).2
    unfold realError at h
    linarith
  have hρ := density_nonneg M
  calc
    _ = |(squarefreeCount M X - density M * X * S) - density M * X * T| := by
      rw [hmean]
      congr 1
      ring
    _ ≤ |squarefreeCount M X - density M * X * S| + |density M * X * T| := abs_sub _ _
    _ ≤ B * realCount M (Real.sqrt X) + density M * X *
        (density M / Real.sqrt X + 2 * B / (Real.sqrt X) ^ 2) := by
      apply add_le_add hfinite
      rw [abs_mul, abs_of_nonneg (mul_nonneg hρ hX.le)]
      exact mul_le_mul_of_nonneg_left htail (mul_nonneg hρ hX.le)
    _ ≤ B * (density M * Real.sqrt X + B) + density M * X *
        (density M / Real.sqrt X + 2 * B / (Real.sqrt X) ^ 2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hc hB) _
    _ = _ := by
      have hid (s : ℝ) (hs : s ≠ 0) :
          B * (density M * s + B) + density M * s ^ 2 *
            (density M / s + 2 * B / s ^ 2) =
          (B * density M + density M ^ 2) * s + B ^ 2 + 2 * density M * B := by
        field_simp
        ring
      convert hid (Real.sqrt X) (ne_of_gt ht) using 1
      rw [Real.sq_sqrt hX.le]

/-- At a fixed root cutoff R, the error has an explicit constant times sqrt X. -/
theorem squarefreeCount_error_above_cutoff {M : ℕ} (hM : M ≠ 0) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B)
    {X : ℝ} (hX : R ^ 2 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B * density M + density M ^ 2 + (B ^ 2 + 2 * density M * B) / R) * Real.sqrt X := by
  have hX0 : 0 < X := lt_of_lt_of_le (sq_pos_of_pos hR) hX
  have hroot : R ≤ Real.sqrt X := (Real.le_sqrt hR.le hX0.le).mpr hX
  have hρ := density_nonneg M
  have hC : 0 ≤ B ^ 2 + 2 * density M * B := by positivity
  have hprod := mul_le_mul_of_nonneg_left hroot
    (div_nonneg hC hR.le)
  have heq : (B ^ 2 + 2 * density M * B) / R * R = B ^ 2 + 2 * density M * B :=
    div_mul_cancel₀ _ (ne_of_gt hR)
  rw [heq] at hprod
  have h := squarefreeCount_error_sharp hM hB hE hX0
  nlinarith

/-- For wheel 210 the analytic expression is completely numerical. -/
theorem squarefreeCount_210_error_sharp {X : ℝ} (hX : 0 < X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (488 / 1225 : ℝ) * Real.sqrt X + 3657 / 1225 := by
  have h := squarefreeCount_error_sharp (by norm_num : 210 ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 53 / 35) (fun t ht => by
      simpa only [realError, density_210] using centered_discrepancy_210 ht) hX
  norm_num [density_210] at h ⊢
  linarith

/-- The large-X half of the manuscript's fixed-cutoff squarefree verification. -/
theorem squarefreeCount_210_error_ge_40000 {X : ℝ} (hX : 40000 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (101257 / 245000 : ℝ) * Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : 210 ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 53 / 35) (by norm_num : (0 : ℝ) < 200)
    (fun t ht => by
      simpa only [realError, density_210] using centered_discrepancy_210 ht)
    (by norm_num; exact hX)
  norm_num [density_210] at h ⊢
  exact h

end BrunTitchmarsh
