import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Summatory Divisor Power Σ σ_2(k) through n = 18 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 18, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2567) := by
  unfold target_pred
  simp only [← Nat.cast_pow, ← Nat.cast_sum]
  exact_mod_cast (show (2567:ℕ) ≤ (∑ k ∈ Finset.Icc 1 (18:ℕ), ∑ d ∈ k.divisors, d^2) by decide)
end SharpBounds

#print axioms SharpBounds.target_bound
