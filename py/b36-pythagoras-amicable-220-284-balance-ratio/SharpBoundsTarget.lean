module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

public section

open Classical

namespace SharpBounds

/-- Classical Amicable Pair Balance Ratio m / n ≥ C for (220, 284) (`exists 1 < m < n <= 300 amicable, C <= m / n  (220 / 284 = 55 / 71 = 0.774648...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m n : ℕ, 1 < m ∧ m < n ∧ n ≤ 300 ∧ (((Finset.Icc 1 (m - 1)).filter (fun d => d ∣ m)).sum id) = n ∧ (((Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n)).sum id) = m ∧ C * (n : ℝ) ≤ (m : ℝ)

open Finset ArithmeticFunction

private theorem proper_eq (m n : ℕ) (hm : 0 < m) (h : sigma 1 m = m+n) :
    (((Icc 1 (m-1)).filter (fun d => d ∣ m)).sum id) = n := by
  have he : (Icc 1 (m-1)).filter (fun d => d ∣ m) = m.properDivisors := by
    rw [Nat.properDivisors, ← Ico_add_one_right_eq_Icc, show m - 1 + 1 = m by omega]
  rw [he]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change ∑ d ∈ m.properDivisors, d = n
  omega

private theorem first_pair : sigma 1 220 = 220 + 284 ∧ sigma 1 284 = 220 + 284 := by
  constructor
  · rw [show (220 : ℕ) = (2 ^ 2 * 5 ^ 1) * 11 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 2 * 5 ^ 1) (11 ^ 1)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 2) (5 ^ 1)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  · rw [show (284 : ℕ) = 2 ^ 2 * 71 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 2) (71 ^ 1)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by decide : Nat.Prime 71)]
    norm_num [Finset.sum_range_succ]

theorem target_bound : target_pred (55/71) := by
  refine ⟨220, 284, by decide, by decide, by decide, proper_eq _ _ (by decide) first_pair.1,
    proper_eq _ _ (by decide) ?_, by norm_num⟩
  exact first_pair.2.trans (Nat.add_comm _ _)

end SharpBounds

#print axioms SharpBounds.target_bound
