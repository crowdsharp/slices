import CramerPrimeGapsDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

namespace CramerPrimeGapsDag.CramerSmallPrimesShard500

open Specs

private theorem gap_of_witness {p q G : ℕ} (hgap : ∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m)
    (hw : ∃ r : ℕ, p < r ∧ r ≤ p + G ∧ Nat.Prime r) : q - p ≤ G := by
  obtain ⟨r, hpr, hrg, hr⟩ := hw
  have hqr : q ≤ r := by
    by_contra! h
    exact hgap r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hr
  omega

private theorem next_3 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 6) :
    ∃ r : ℕ, p < r ∧ r ≤ p + 2 ∧ Nat.Prime r := by
  by_cases h5 : p < 5
  · exact ⟨5, h5, by omega, by norm_num⟩
  exact ⟨7, by omega, by omega, by norm_num⟩

private theorem next_7 (p : ℕ) (hlo : 7 ≤ p) (hhi : p ≤ 22) :
    ∃ r : ℕ, p < r ∧ r ≤ p + 4 ∧ Nat.Prime r := by
  by_cases h11 : p < 11
  · exact ⟨11, h11, by omega, by norm_num⟩
  by_cases h13 : p < 13
  · exact ⟨13, h13, by omega, by norm_num⟩
  by_cases h17 : p < 17
  · exact ⟨17, h17, by omega, by norm_num⟩
  by_cases h19 : p < 19
  · exact ⟨19, h19, by omega, by norm_num⟩
  exact ⟨23, by omega, by omega, by norm_num⟩

private theorem next_23 (p : ℕ) (hlo : 23 ≤ p) (hhi : p ≤ 28) :
    ∃ r : ℕ, p < r ∧ r ≤ p + 6 ∧ Nat.Prime r := by
  exact ⟨29, by omega, by omega, by norm_num⟩

private theorem next_29 (p : ℕ) (hlo : 29 ≤ p) (hhi : p ≤ 500) :
    ∃ r : ℕ, p < r ∧ r ≤ p + 18 ∧ Nat.Prime r := by
  by_cases h47 : p < 47
  · exact ⟨47, h47, by omega, by norm_num⟩
  by_cases h61 : p < 61
  · exact ⟨61, h61, by omega, by norm_num⟩
  by_cases h79 : p < 79
  · exact ⟨79, h79, by omega, by norm_num⟩
  by_cases h97 : p < 97
  · exact ⟨97, h97, by omega, by norm_num⟩
  by_cases h113 : p < 113
  · exact ⟨113, h113, by omega, by norm_num⟩
  by_cases h131 : p < 131
  · exact ⟨131, h131, by omega, by norm_num⟩
  by_cases h149 : p < 149
  · exact ⟨149, h149, by omega, by norm_num⟩
  by_cases h167 : p < 167
  · exact ⟨167, h167, by omega, by norm_num⟩
  by_cases h181 : p < 181
  · exact ⟨181, h181, by omega, by norm_num⟩
  by_cases h199 : p < 199
  · exact ⟨199, h199, by omega, by norm_num⟩
  by_cases h211 : p < 211
  · exact ⟨211, h211, by omega, by norm_num⟩
  by_cases h229 : p < 229
  · exact ⟨229, h229, by omega, by norm_num⟩
  by_cases h241 : p < 241
  · exact ⟨241, h241, by omega, by norm_num⟩
  by_cases h257 : p < 257
  · exact ⟨257, h257, by omega, by norm_num⟩
  by_cases h271 : p < 271
  · exact ⟨271, h271, by omega, by norm_num⟩
  by_cases h283 : p < 283
  · exact ⟨283, h283, by omega, by norm_num⟩
  by_cases h293 : p < 293
  · exact ⟨293, h293, by omega, by norm_num⟩
  by_cases h311 : p < 311
  · exact ⟨311, h311, by omega, by norm_num⟩
  by_cases h317 : p < 317
  · exact ⟨317, h317, by omega, by norm_num⟩
  by_cases h331 : p < 331
  · exact ⟨331, h331, by omega, by norm_num⟩
  by_cases h349 : p < 349
  · exact ⟨349, h349, by omega, by norm_num⟩
  by_cases h367 : p < 367
  · exact ⟨367, h367, by omega, by norm_num⟩
  by_cases h383 : p < 383
  · exact ⟨383, h383, by omega, by norm_num⟩
  by_cases h401 : p < 401
  · exact ⟨401, h401, by omega, by norm_num⟩
  by_cases h419 : p < 419
  · exact ⟨419, h419, by omega, by norm_num⟩
  by_cases h433 : p < 433
  · exact ⟨433, h433, by omega, by norm_num⟩
  by_cases h449 : p < 449
  · exact ⟨449, h449, by omega, by norm_num⟩
  by_cases h467 : p < 467
  · exact ⟨467, h467, by omega, by norm_num⟩
  by_cases h479 : p < 479
  · exact ⟨479, h479, by omega, by norm_num⟩
  by_cases h491 : p < 491
  · exact ⟨491, h491, by omega, by norm_num⟩
  exact ⟨509, by omega, by omega, by norm_num⟩

private theorem exp_two_lt_nine : Real.exp 2 < 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h := Real.exp_one_lt_three
  have hh := Real.exp_pos 1
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 3 + Real.exp 1 by linarith)]

private theorem exp_three_lt_twentyseven : Real.exp 3 < 27 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  have h := mul_lt_mul'' exp_two_lt_nine Real.exp_one_lt_three (Real.exp_pos 2).le (Real.exp_pos 1).le
  norm_num at h ⊢
  exact h

private theorem exp_three_half_lt_seven : Real.exp (3/2 : ℝ) < 7 := by
  have hs : Real.exp (3/2 : ℝ) ^ 2 = Real.exp 3 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  by_contra! h
  have h49 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 7 by norm_num) h 2
  linarith only [h49, hs, exp_three_lt_twentyseven]

private theorem log_ge {a b : ℝ} (h : Real.exp a ≤ b) : a ≤ Real.log b := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

private theorem finish {p q G : ℕ} {a : ℝ} (hg : q - p ≤ G)
    (ha : 0 ≤ a) (hl : a ≤ Real.log (p : ℝ)) (hG : (G : ℝ) ≤ 2 * a ^ 2) :
    ((q-p : ℕ) : ℝ) ≤ 2 * (Real.log (p : ℝ)) ^ 2 :=
  (show ((q-p : ℕ) : ℝ) ≤ (G : ℝ) by exact_mod_cast hg).trans
    (hG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hl 2) (by norm_num)))

theorem cramer_small_primes_500_ok : CramerSmallPrimesShard500Spec := by
  intro p q h3 h500 _ _ _ hgap
  by_cases h6 : p ≤ 6
  · have hl : (1 : ℝ) ≤ Real.log p := log_ge (Real.exp_one_lt_three.le.trans (by exact_mod_cast h3))
    exact finish (gap_of_witness hgap (next_3 p h3 h6)) (by norm_num) hl (by norm_num)
  by_cases h22 : p ≤ 22
  · have hl : (3/2 : ℝ) ≤ Real.log p := log_ge
      (exp_three_half_lt_seven.le.trans (by exact_mod_cast (show 7 ≤ p by omega)))
    exact finish (gap_of_witness hgap (next_7 p (by omega) h22)) (by norm_num) hl (by norm_num)
  by_cases h28 : p ≤ 28
  · have hl : (2 : ℝ) ≤ Real.log p := log_ge
      (exp_two_lt_nine.le.trans (by exact_mod_cast (show 9 ≤ p by omega)))
    exact finish (gap_of_witness hgap (next_23 p (by omega) h28)) (by norm_num) hl (by norm_num)
  · have hl : (3 : ℝ) ≤ Real.log p := log_ge
      (exp_three_lt_twentyseven.le.trans (by exact_mod_cast (show 27 ≤ p by omega)))
    exact finish (gap_of_witness hgap (next_29 p (by omega) h500)) (by norm_num) hl (by norm_num)

#print axioms cramer_small_primes_500_ok

end CramerPrimeGapsDag.CramerSmallPrimesShard500
