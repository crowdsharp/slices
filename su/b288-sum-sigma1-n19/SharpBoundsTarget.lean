import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Summatory Divisor Power Σ σ_1(k) through n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 19, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 1))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (297) := by
  unfold target_pred
  simp only [← Nat.cast_pow, ← Nat.cast_sum]
  exact_mod_cast (show (297:ℕ) ≤ (∑ k ∈ Finset.Icc 1 (19:ℕ), ∑ d ∈ k.divisors, d^1) by decide)
end SharpBounds

#print axioms SharpBounds.target_bound
