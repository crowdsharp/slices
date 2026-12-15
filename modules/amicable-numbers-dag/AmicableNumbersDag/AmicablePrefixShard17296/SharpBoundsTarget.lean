import AmicableNumbersDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

namespace AmicableNumbersDag.AmicablePrefixShard17296

open Specs ArithmeticFunction
open scoped sigma

private theorem sigma_two_pow_four : σ 1 (2 ^ 4) = 31 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  norm_num [Finset.sum_range_succ]

private theorem sigma_at_prime {p : ℕ} (hp : p.Prime) : σ 1 p = 1 + p := by
  nth_rw 1 [← pow_one p]
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private theorem amicable_17296_18416 : IsAmicablePair 17296 18416 := by
  refine ⟨by decide, ?_, ?_⟩
  · change (∑ d ∈ Nat.divisors 17296, d) = _
    rw [← sigma_one_apply, show (17296 : ℕ) = 2 ^ 4 * 23 * 47 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (2 ^ 4 * 23) 47 by decide),
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (2 ^ 4) 23 by decide),
      sigma_two_pow_four, sigma_at_prime (show Nat.Prime 23 by norm_num),
      sigma_at_prime (show Nat.Prime 47 by norm_num)]
    decide
  · change (∑ d ∈ Nat.divisors 18416, d) = _
    rw [← sigma_one_apply, show (18416 : ℕ) = 2 ^ 4 * 1151 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (2 ^ 4) 1151 by decide),
      sigma_two_pow_four, sigma_at_prime (show Nat.Prime 1151 by norm_num)]
    decide

theorem amicable_prefix_17296_ok : AmicablePrefixShard17296Spec :=
  fun _ hN => ⟨17296, 18416, hN, amicable_17296_18416⟩

#print axioms amicable_prefix_17296_ok

end AmicableNumbersDag.AmicablePrefixShard17296
