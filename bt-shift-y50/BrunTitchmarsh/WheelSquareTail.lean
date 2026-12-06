import BrunTitchmarsh.WeightedTail
import BrunTitchmarsh.SquarefreeEnvelope

/-! Coprime reciprocal-square tails bounded by wheel density and discrepancy. -/
namespace BrunTitchmarsh
open Finset

theorem indicator_le_one (M n : ℕ) : unitIndicator M n ≤ 1 := by
  unfold unitIndicator
  split_ifs <;> norm_num

theorem abs_wheelMoebius_le_indicator (M n : ℕ) :
    |wheelMoebius M n| ≤ (unitIndicator M n : ℝ) := by
  by_cases h : n.Coprime M
  · rw [unitIndicator, if_pos h]
    simpa using abs_wheelMoebius_le_one M n
  · simp [wheelMoebius, coprimeRestriction_apply, unitIndicator, h]

theorem sum_indicator_Icc (M N : ℕ) :
    (∑ n ∈ Icc 1 N, (unitIndicator M n : ℝ)) = (prefixCount M N : ℝ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right, prefixCount, Int.cast_sum]
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm]

theorem sum_indicator_shift (M N K : ℕ) :
    (∑ k ∈ range K, (unitIndicator M (k + (N + 1)) : ℝ)) =
      realCount M ((K + N : ℕ) : ℝ) - realCount M (N : ℝ) := by
  have hid : (∑ k ∈ range K, (unitIndicator M (k + (N + 1)) : ℝ)) =
      (block M N K : ℝ) := by
    simp only [block, Int.cast_sum]
    apply sum_congr rfl
    intro k _
    congr 2
    omega
  rw [hid, block_eq_prefix_sub]
  simp only [realCount, Nat.floor_natCast, Int.cast_sub]
  rw [Nat.add_comm N K]

theorem indicator_div_sq_summable (M : ℕ) :
    Summable (fun n : ℕ => (unitIndicator M n : ℝ) / (n : ℝ) ^ 2) := by
  have hs := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (by exact_mod_cast indicator_nonneg M n)
    (sq_nonneg _)) _ hs
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast indicator_le_one M n) (sq_nonneg _)

/-- The coprime tail starts strictly beyond t, including when t is an integer. -/
theorem wheel_reciprocal_square_tail {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x : ℝ, 0 ≤ x → |realError M x| ≤ B) {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, (unitIndicator M (k + (⌊t⌋₊ + 1)) : ℝ) /
      ((k + (⌊t⌋₊ + 1) : ℕ) : ℝ) ^ 2) ≤ density M / t + 2 * B / t ^ 2 := by
  apply weighted_reciprocal_square_tail
    (a := fun k : ℕ => (unitIndicator M (k + (⌊t⌋₊ + 1)) : ℝ))
    (N := ⌊t⌋₊) (ρ := density M) (D := 2 * B) ht (by
      exact_mod_cast (Nat.lt_floor_add_one t).le) (density_nonneg M) (by positivity)
  · intro K _
    rw [sum_indicator_shift]
    have heq : realCount M (⌊t⌋₊ : ℝ) = realCount M t := by simp [realCount]
    rw [heq]
    have hu := (abs_le.mp (hE ((K + ⌊t⌋₊ : ℕ) : ℝ) (by positivity))).2
    have hl := (abs_le.mp (hE t ht.le)).1
    unfold realError at hu hl
    linarith
  · exact (indicator_div_sq_summable M).comp_injective
      (i := fun k : ℕ => k + (⌊t⌋₊ + 1)) (fun _ _ h => Nat.add_right_cancel h)

theorem wheelMoebius_abs_tail_of_discrepancy {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x : ℝ, 0 ≤ x → |realError M x| ≤ B) {t : ℝ} (ht : 0 < t) :
    |∑' k : ℕ, wheelMoebius M (k + (⌊t⌋₊ + 1)) /
      ((k + (⌊t⌋₊ + 1) : ℕ) : ℝ) ^ 2| ≤ density M / t + 2 * B / t ^ 2 := by
  have hs := (indicator_div_sq_summable M).comp_injective
      (i := fun k : ℕ => k + (⌊t⌋₊ + 1)) (fun _ _ h => Nat.add_right_cancel h)
  have h := tsum_of_norm_bounded (f := fun k : ℕ => wheelMoebius M (k + (⌊t⌋₊ + 1)) /
    ((k + (⌊t⌋₊ + 1) : ℕ) : ℝ) ^ 2) hs.hasSum (fun k => by
      simp only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (abs_wheelMoebius_le_indicator M _) (sq_nonneg _))
  exact h.trans (wheel_reciprocal_square_tail hB hE ht)

end BrunTitchmarsh
