import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Totient

namespace SharpBounds

/-- Gauss's totient divisor sum identity: `∑_{d | n} φ(d) ≥ C * n` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    C * (n : ℝ) ≤ ∑ d ∈ Nat.divisors n, (Nat.totient d : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n hn
  rw [one_mul,← Nat.cast_sum,Nat.sum_totient]

end SharpBounds

#print axioms SharpBounds.target_bound
