import TotientSummatoryDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

namespace TotientSummatoryDag.SmallPrefixTotientShard64

open Specs

private def totients : List ℕ :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4,
   12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20,
   12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18,
   24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32,
   24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32]

private def totals : List ℕ :=
  [0, 1, 2, 4, 6, 10, 12, 18, 22, 28, 32, 42, 46,
   58, 64, 72, 80, 96, 102, 120, 128, 140, 150, 172, 180, 200,
   212, 230, 242, 270, 278, 308, 324, 344, 360, 384, 396, 432, 450,
   474, 490, 530, 542, 584, 604, 628, 650, 696, 712, 754, 774, 806,
   830, 882, 900, 940, 964, 1000, 1028, 1086, 1102, 1162, 1192, 1228, 1260]

-- Check each totient separately, so kernel reduction only counts up to 64 residues.
set_option maxRecDepth 2048 in
private theorem totient_entry (n : ℕ) (hn : n ≤ 64) :
    Nat.totient n = totients[n]?.getD 0 := by
  interval_cases n <;> decide

private theorem totals_step (n : ℕ) (hn : n < 64) :
    totals[n + 1]?.getD 0 = totals[n]?.getD 0 + totients[n + 1]?.getD 0 := by
  interval_cases n <;> rfl

private theorem prefix_entry (n : ℕ) (hn : n ≤ 64) :
    (Finset.Icc 1 n).sum Nat.totient = totals[n]?.getD 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih (by omega), totient_entry _ hn]
      exact (totals_step n (by omega)).symm

private theorem finite_bounds (N : ℕ) (h₁ : 16 ≤ N) (h₂ : N ≤ 64) :
    1000 * (Finset.Icc 1 N).sum Nat.totient ≤ 303 * N ^ 2 + 1000 * N ∧
    305 * N ^ 2 ≤ 1000 * (Finset.Icc 1 N).sum Nat.totient + 1000 * N := by
  rw [prefix_entry N h₂]
  interval_cases N <;> decide

private theorem coefficient_bounds :
    (303 / 1000 : ℝ) ≤ 3 / Real.pi ^ 2 ∧ 3 / Real.pi ^ 2 ≤ 305 / 1000 := by
  have hlow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3.1415 by norm_num) Real.pi_gt_d4.le 2
  have hhigh := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  have hpos : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  constructor
  · apply (le_div_iff₀ hpos).2
    linarith only [hhigh]
  · apply (div_le_iff₀ hpos).2
    linarith only [hlow]

private theorem one_le_loglog {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log (Real.log x) := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log (16 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hexp : Real.exp 1 ≤ Real.log x := by
    rw [hlog16] at hlog
    linarith only [hlog, Real.log_two_gt_d9, Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hexp)).2 hexp

theorem small_prefix_totient_64_ok : SmallPrefixTotientShard64Spec := by
  intro N h₁ h₂
  let S := (Finset.Icc 1 N).sum Nat.totient
  obtain ⟨ha, hb⟩ := finite_bounds N h₁ h₂
  have ha' : 1000 * (S : ℝ) ≤ 303 * (N : ℝ) ^ 2 + 1000 * (N : ℝ) := by exact_mod_cast ha
  have hb' : 305 * (N : ℝ) ^ 2 ≤ 1000 * (S : ℝ) + 1000 * (N : ℝ) := by exact_mod_cast hb
  have hlo := mul_le_mul_of_nonneg_right coefficient_bounds.1 (sq_nonneg (N : ℝ))
  have hhi := mul_le_mul_of_nonneg_right coefficient_bounds.2 (sq_nonneg (N : ℝ))
  have habs : |(S : ℝ) - (3 / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤ (N : ℝ) :=
    abs_le.mpr ⟨by linarith only [hb', hhi], by linarith only [ha', hlo]⟩
  have hlog := one_le_loglog (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast h₁)
  simpa only [one_mul] using
    habs.trans (le_mul_of_one_le_right (Nat.cast_nonneg N) hlog)

#print axioms small_prefix_totient_64_ok

end TotientSummatoryDag.SmallPrefixTotientShard64
