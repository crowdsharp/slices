import BrunTitchmarsh.SquarefreeMeanValue
import BrunTitchmarsh.ReciprocalSquareTail
import BrunTitchmarsh.Wheel210

/-! A fully proved squarefree-count envelope from any wheel discrepancy bound.
The explicit coefficient B+2ρ is a coarse bound, not the manuscript's sharper
finite-jump-certified κ. The wheel-210 application is unconditional.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem density_nonneg (M : ℕ) : 0 ≤ density M := by
  rw [density_eq_totient]
  positivity

theorem squarefreeCount_inclusion_exclusion_unrestricted (M : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    squarefreeCount M X = ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊,
      wheelMoebius M b * realCount M (X / (b : ℝ) ^ 2) := by
  classical
  rw [squarefreeCount_inclusion_exclusion M hX, sum_filter]
  apply sum_congr rfl
  intro b _
  rw [wheelMoebius, coprimeRestriction_apply]
  split_ifs <;> simp

/-- Error before replacing the finite Möbius sum by its infinite mean. -/
theorem squarefreeCount_finite_error {M : ℕ} {B X : ℝ} (hX : 0 ≤ X)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) :
    |squarefreeCount M X - density M * X *
      (∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, wheelMoebius M b / (b : ℝ) ^ 2)| ≤
        B * (⌊Real.sqrt X⌋₊ : ℝ) := by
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
    _ ≤ ∑ b ∈ Icc 1 ⌊Real.sqrt X⌋₊, B := by
      apply sum_le_sum
      intro b _
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (abs_wheelMoebius_le_one M b)
        (hE _ (div_nonneg hX (sq_nonneg _))) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [Nat.card_Icc, mul_comm]

theorem wheelMoebius_abs_tail {M N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, wheelMoebius M (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2| ≤
      1 / (N : ℝ) := by
  apply abs_tail_le_inv (f := fun d : ℕ => wheelMoebius M d / (d : ℝ) ^ 2) (N := N) _ hN
  intro n
  rw [abs_div, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_wheelMoebius_le_one M n) (sq_nonneg _)

theorem real_div_floor_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    X / (⌊Real.sqrt X⌋₊ : ℝ) ≤ 2 * Real.sqrt X := by
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hr1 : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hX0).mpr (by simpa using hX)
  have hN1 : 1 ≤ ⌊Real.sqrt X⌋₊ := (Nat.one_le_floor_iff _).mpr hr1
  have hNr : (1 : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by exact_mod_cast hN1
  have hroot : Real.sqrt X ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt X)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [Real.sq_sqrt hX0,
    mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg X)]

/-- A discrepancy bound gives a squarefree envelope with explicit coefficient B+2ρ. -/
theorem squarefreeCount_error_of_wheel {M : ℕ} (hM : M ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → |realError M t| ≤ B) {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      (B + 2 * density M) * Real.sqrt X := by
  let N := ⌊Real.sqrt X⌋₊
  let S := ∑ b ∈ Icc 1 N, wheelMoebius M b / (b : ℝ) ^ 2
  let T := ∑' k : ℕ, wheelMoebius M (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff _).mpr
    ((Real.le_sqrt (by norm_num) hX0).mpr (by simpa using hX))
  have hS : S = ∑ b ∈ range (N + 1), wheelMoebius M b / (b : ℝ) ^ 2 := by
    dsimp [S]
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
    simp
  have hsplit : S + T = ∑' d : ℕ, wheelMoebius M d / (d : ℝ) ^ 2 := by
    rw [hS]
    exact (wheelMoebius_div_sq_summable M).sum_add_tsum_nat_add (N + 1)
  have hmean : squarefreeDensity M = density M * (S + T) := by
    rw [hsplit, density_mul_wheelMoebius_sum hM]
  have hfinite : |squarefreeCount M X - density M * X * S| ≤ B * (N : ℝ) :=
    squarefreeCount_finite_error hX0 hE
  have htail : |T| ≤ 1 / (N : ℝ) := wheelMoebius_abs_tail hN1
  have hρ := density_nonneg M
  calc
    _ = |(squarefreeCount M X - density M * X * S) - density M * X * T| := by
      rw [hmean]
      congr 1
      ring
    _ ≤ |squarefreeCount M X - density M * X * S| + |density M * X * T| := abs_sub _ _
    _ ≤ B * (N : ℝ) + density M * X * (1 / (N : ℝ)) := by
      apply add_le_add hfinite
      rw [abs_mul, abs_of_nonneg (mul_nonneg hρ hX0)]
      exact mul_le_mul_of_nonneg_left htail (mul_nonneg hρ hX0)
    _ = B * (N : ℝ) + density M * (X / (N : ℝ)) := by ring
    _ ≤ B * Real.sqrt X + density M * (2 * Real.sqrt X) :=
      add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg X)) hB)
        (mul_le_mul_of_nonneg_left (real_div_floor_sqrt_le hX) hρ)
    _ = _ := by ring

/-- Unconditional wheel-210 squarefree estimate; 69/35 is a coarse constant. -/
theorem squarefreeCount_210_error {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤ (69 / 35 : ℝ) * Real.sqrt X := by
  have h := squarefreeCount_error_of_wheel (by norm_num : 210 ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 53 / 35) (fun t ht => by
      simpa only [realError, density_210] using centered_discrepancy_210 ht) hX
  norm_num [density_210] at h ⊢
  exact h

/-- A fully unconditional upsilon envelope at the principal wheel, using the
coarse squarefree coefficient proved here and the already proved finite V. -/
theorem upsilonSum_210_error {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤
      max (69 / 35 : ℝ) (squarefreeDensity 210) * Real.sqrt W * convolutionHalfMass 210 :=
  upsilonSum_error_bound_density (by norm_num) (fun _ hX => squarefreeCount_210_error hX) hW

end BrunTitchmarsh
