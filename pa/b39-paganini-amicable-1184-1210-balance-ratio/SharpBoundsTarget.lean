module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

open Classical

namespace SharpBounds

/-- Paganini Second Amicable Pair Balance Ratio m / n ≥ C for (1184, 1210) (`exists 300 < m < n <= 1300 amicable, m / n >= C  (1184 / 1210 = 592 / 605 = 0.978512...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m n : ℕ, 300 < m ∧ m < n ∧ n ≤ 1300 ∧ (((Finset.Icc 1 (m - 1)).filter (fun d => d ∣ m)).sum id) = n ∧ (((Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n)).sum id) = m ∧ C * (n : ℝ) ≤ (m : ℝ)

open Finset ArithmeticFunction

private theorem proper_eq (m n : ℕ) (hm : 0 < m) (h : sigma 1 m = m+n) :
    (((Icc 1 (m-1)).filter (fun d => d ∣ m)).sum id) = n := by
  have he : (Icc 1 (m-1)).filter (fun d => d ∣ m) = m.properDivisors := by
    rw [Nat.properDivisors, ← Ico_add_one_right_eq_Icc, show m - 1 + 1 = m by omega]
  rw [he]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change ∑ d ∈ m.properDivisors, d = n
  omega

private theorem paganini : sigma 1 1184 = 1184 + 1210 ∧ sigma 1 1210 = 1184 + 1210 := by
  constructor
  · rw [show (1184 : ℕ) = 2 ^ 5 * 37 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 5) (37 ^ 1)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    norm_num [Finset.sum_range_succ]
  · rw [show (1210 : ℕ) = (2 ^ 1 * 5 ^ 1) * 11 ^ 2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 1 * 5 ^ 1) (11 ^ 2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 1) (5 ^ 1)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]

theorem target_bound : target_pred (592/605) := by
  refine ⟨1184, 1210, by decide, by decide, by decide, proper_eq _ _ (by decide) paganini.1,
    proper_eq _ _ (by decide) ?_, by norm_num⟩
  exact paganini.2.trans (Nat.add_comm _ _)

end SharpBounds

#print axioms SharpBounds.target_bound
