import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors

namespace SharpBounds

/-- Amicable Pair (2620, 2924): σ(2620) = σ(2924) = 5544 (Classical amicable pair (2620, 2924)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 2620, d = 2620 + 2924) ∧ (∑ d ∈ Nat.divisors 2924, d = 2620 + 2924) ∧ (2620 : ℝ) ≤ C

theorem target_bound : target_pred (2620) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
