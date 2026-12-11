import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Exact minimum of `φ(n)/n` on `1 ≤ n ≤ 60` (`C = 4/15`, attained at `n = 30, 60`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 60 →
    C ≤ (Nat.totient n : ℝ) / (n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4/15) := by
  intro n hn hmax
  have h : 4*n ≤ 15 * Nat.totient n := by interval_cases n <;> decide
  have hj : (4:ℝ)*(n:ℝ) ≤ 15 * (Nat.totient n : ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (by exact_mod_cast (Nat.zero_lt_of_lt hn))).mpr
  linarith only [hj]

end SharpBounds

#print axioms SharpBounds.target_bound
