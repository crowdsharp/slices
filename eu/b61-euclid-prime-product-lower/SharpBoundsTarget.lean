import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Bertrand

namespace SharpBounds

/-- Euclid's elementary prime upper bound: `Nat.nth Nat.Prime n ≤ C^(2^n)` for all `n` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  1 < C ∧ ∀ n : ℕ, (Nat.nth Nat.Prime n : ℝ) ≤ C ^ (2 ^ n)

end SharpBounds

namespace SharpBounds

private theorem next_prime (n : ℕ) : Nat.nth Nat.Prime (n+1) ≤ 2*Nat.nth Nat.Prime n := by
  obtain ⟨q,hq,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n)
    (Nat.prime_nth_prime n).ne_zero
  have hnext : Nat.nth Nat.Prime (n+1) ≤ q := by
    by_contra! h
    exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
  exact hnext.trans hle

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num,?_⟩
  intro n
  have h : Nat.nth Nat.Prime n ≤ 2^(2^n) := by
    induction n with
    | zero => norm_num [Nat.nth_prime_zero_eq_two]
    | succ n ih =>
      apply (next_prime n).trans
      calc
        2*Nat.nth Nat.Prime n ≤ 2*2^(2^n) := Nat.mul_le_mul_left _ ih
        _ = 2^(2^n+1) := by rw [pow_succ, mul_comm]
        _ ≤ 2^(2^(n+1)) := by
          apply Nat.pow_le_pow_right (by decide)
          have hp : 0 < (2:ℕ)^n := by positivity
          rw [pow_succ (2:ℕ) n]
          omega
  exact_mod_cast h

end SharpBounds

#print axioms SharpBounds.target_bound
