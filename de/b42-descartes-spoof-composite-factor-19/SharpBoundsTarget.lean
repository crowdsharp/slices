import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest Prime Divisor p ≤ C Breaking Primality of Descartes's Spoof Factor 22,021 = 19² · 61 (`min{p prime : p | 22021} <= C  (61 -> sharp 19, where 3^2 * 7^2 * 11^2 * 13^2 * 22021 spoofs sigma*(N)=2N)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ 22021 ∧ 13 * 57 * 133 * 183 * (22021 + 1) = 2 * (3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 22021) ∧ (p : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (19 : ℝ) := by
  exact ⟨19, by norm_num, by decide +kernel, by decide +kernel, by norm_num⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
