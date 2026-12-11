import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Elementary bound `2^(ω(n)) ≤ C * n` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((2 : ℝ) ^ (n.primeFactors.card)) ≤ C * (n : ℝ)

end SharpBounds

namespace SharpBounds

private theorem omegaDivisors (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  rw [← Nat.support_factorization] at hp
  have hpos := Finsupp.mem_support_iff.mp hp
  omega

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  rw [one_mul]
  exact_mod_cast (omegaDivisors n hn).trans (Nat.card_divisors_le_self n)

end SharpBounds

#print axioms SharpBounds.target_bound
