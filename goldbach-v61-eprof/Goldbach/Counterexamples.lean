import Goldbach.LocalSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-! Historical Pass01 obstructions. Revision 3 repairs the old decimal J0
envelope and weakens the sub-half squarefree claim. The counterexamples below
remain true for the old formulas; they do not refute those repairs. -/
noncomputable section
namespace Goldbach
namespace PaperAudit

/-- Exact decimals printed in Lemma 2.4. -/
def quadratic (x : ℝ) : ℝ :=
  (631158147 / 10000000000 : ℝ) * (Real.log x) ^ 2 +
  (5163769802 / 10000000000 : ℝ) * Real.log x +
  (5295157430 / 10000000000 : ℝ)

open scoped BigOperators

/-- The exact unrestricted J0 at an integer cutoff, evaluated in rational arithmetic. -/
def jFinite (N : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 N, if Squarefree d ∧ d.Coprime 6 then
    ∏ p ∈ d.primeFactors, (2 : ℚ) / ((p : ℚ) - 2) else 0

theorem jFinite_seven : jFinite 7 = 31 / 15 := by
  have hI : Finset.Icc 1 7 = {1,2,3,4,5,6,7} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  unfold jFinite
  rw [hI]
  norm_num [h5.squarefree, h7.squarefree, Nat.Coprime, h5.primeFactors, h7.primeFactors]

/-- At W=7 the admissible squarefree divisors are precisely 1,5,7. -/
def jAtSeven : ℝ := 1 + 2 / (5 - 2) + 2 / (7 - 2)

theorem jAtSeven_exact : jAtSeven = 31 / 15 := by norm_num [jAtSeven]

theorem log_seven_lt_two : Real.log 7 < 2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  have h := Real.exp_one_gt_d9
  have he : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [he]
  nlinarith

theorem quadratic_at_seven_lt : quadratic 7 < 182 / 100 := by
  have h0 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have h1 := log_seven_lt_two
  have h2 : (Real.log 7) ^ 2 < 4 := by nlinarith
  unfold quadratic
  nlinarith

theorem seven_quarter_gt : (3 / 2 : ℝ) < (7 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := Real.rpow_lt_rpow (by norm_num : 0 ≤ (3 / 2 : ℝ) ^ (4 : ℕ))
    (by norm_num : (3 / 2 : ℝ) ^ (4 : ℕ) < 7) (by norm_num : (0 : ℝ) < 1 / 4)
  have he : ((3 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 3 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rwa [he] at h

/-- A weaker rational bound is enough to refute the published error envelope. -/
theorem seven_error_bound_lt : (35 / 100 : ℝ) * (7 : ℝ) ^ (-(1 / 4 : ℝ)) < 7 / 30 := by
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2
  nlinarith [seven_quarter_gt]

/-- Lemma 2.4 (4), with its stated interval 5 <= x <= 10^5, is false at 7. -/
theorem lemma24_counterexample :
    ¬ |jAtSeven - quadratic 7| ≤ (35 / 100 : ℝ) * (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro h
  have h0 := le_abs_self (jAtSeven - quadratic 7)
  have h1 := quadratic_at_seven_lt
  have h2 := seven_error_bound_lt
  rw [jAtSeven_exact] at h h0
  linarith

/-- Counterexample stated with the divisor-sum definition of J0, not a substituted value. -/
theorem J0_bound_fails_at_seven :
    ¬ |(jFinite 7 : ℝ) - quadratic 7| ≤
      (35 / 100 : ℝ) * (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [jFinite_seven]
  have hq : ((31 / 15 : ℚ) : ℝ) = 31 / 15 := by norm_num
  rw [hq]
  have h := lemma24_counterexample
  rwa [jAtSeven_exact] at h

/-- The proposed sub-sqrt exponent does not control the stated squareful tail. -/
theorem midpoint_exponent_gap :
    (277 / (64 * (8 + 1)) : ℚ) < 1 / 2 ∧
    (1 / 2 : ℚ) < (8 + 3) / (2 * 8 + 2) := by norm_num

/-- More generally the displayed tail exponent is above 1/2 for every r >= 0. -/
theorem squareful_tail_exponent_gt_half {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) < (r + 3) / (2 * r + 2) := by
  apply (lt_div_iff₀ (by linarith)).2
  linarith

end PaperAudit
end Goldbach
