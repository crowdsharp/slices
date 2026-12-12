/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-divisor-elementary-sqrt/ (or sharded slices/di/b22-divisor-elementary-sqrt/; exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n ≥ 1`, `d(n) ≤ C · √n` (exact optimal `C = 2` at `n = 4`). -/
def B22DivisorElementarySqrtBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * Real.sqrt (n : ℝ)

private noncomputable def primeWeight (p : ℕ) : ℝ :=
  (if p = 2 then 9 / 4 else 1) * (if p = 3 then 4 / 3 else 1)

/-- Above exponent two, increasing the exponent by one multiplies the squared divisor
count by at most two and the prime power by at least two. -/
private theorem primePower_sq_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((a : ℝ) + 1) ^ 2 ≤ primeWeight p * (p : ℝ) ^ a := by
  have hp2Nat := hp.two_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2Nat
  have small : ∀ k : ℕ, k ≤ 2 → ((k : ℝ) + 1) ^ 2 ≤ primeWeight p * (p : ℝ) ^ k := by
    intro k hk
    rcases eq_or_ne p 2 with rfl | h2
    · interval_cases k <;> norm_num [primeWeight]
    rcases eq_or_ne p 3 with rfl | h3
    · interval_cases k <;> norm_num [primeWeight]
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    interval_cases k <;> norm_num [primeWeight, h2, h3] <;>
      first | omega | nlinarith [sq_nonneg ((p : ℝ) - 5)]
  rcases le_total a 2 with ha | ha
  · exact small a ha
  revert ha
  suffices ∀ k : ℕ, 2 ≤ k → ((k : ℝ) + 1) ^ 2 ≤ primeWeight p * (p : ℝ) ^ k by
    exact this a
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact small 2 le_rfl
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_succ, pow_succ (p : ℝ)]
    calc
      ((k : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) - 2)]
      _ ≤ 2 * (primeWeight p * (p : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (p : ℝ) * (primeWeight p * (p : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hp2 ((sq_nonneg _).trans ih)
      _ = primeWeight p * ((p : ℝ) ^ k * p) := by ring

private theorem prod_primeWeight_le (s : Finset ℕ) : (∏ p ∈ s, primeWeight p) ≤ 3 := by
  simp only [primeWeight, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  split_ifs <;> norm_num

theorem divisor_bound_sqrt_three : B22DivisorElementarySqrtBound (Real.sqrt 3) := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    simp
  have hsq : (n.divisors.card : ℝ) ^ 2 ≤ 3 * n := calc
    (n.divisors.card : ℝ) ^ 2 =
        ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ 2 := by
      rw [hcard, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, primeWeight p * (p : ℝ) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun _ hp =>
        primePower_sq_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, primeWeight p) * (n : ℝ) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg ((↑) : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hn0).symm
    _ ≤ 3 * n := mul_le_mul_of_nonneg_right (prod_primeWeight_le _) (Nat.cast_nonneg n)
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The bound is attained at twelve, which has six positive divisors. -/
theorem divisor_bound_optimal {C : ℝ} (hC : B22DivisorElementarySqrtBound C) :
    Real.sqrt 3 ≤ C := by
  have hpeak : Real.sqrt 3 * Real.sqrt 12 = (6 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) * 12 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 12))).mp
  rw [hpeak]
  simpa only [show (12 : ℕ).divisors.card = 6 by decide, Nat.cast_ofNat] using hC 12 (by decide)

theorem target_bound : B22DivisorElementarySqrtBound (173205081 / 100000000) := by
  intro n hn
  refine (divisor_bound_sqrt_three n hn).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

end SharpBounds

#print axioms SharpBounds.divisor_bound_optimal
#print axioms SharpBounds.target_bound
