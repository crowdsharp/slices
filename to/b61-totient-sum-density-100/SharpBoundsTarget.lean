import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Totient summatory density at `N = 100`: `(∑_{n=1}^{100} φ(n)) / 100^2 ≥ C` (exact `0.3044`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ (∑ n ∈ Finset.Icc 1 N, (Nat.totient n : ℝ)) / ((N : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 6000 in
theorem target_bound : target_pred (761/2500) := by
  have h : ∑ n ∈ Finset.Icc 1 100, Nat.totient n = 3044 := by decide
  change _ ≤ (∑ n ∈ Finset.Icc 1 100, (Nat.totient n : ℝ))/((100:ℝ)^2)
  rw [← Nat.cast_sum,h]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
