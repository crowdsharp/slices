import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors

namespace SharpBounds

/-- Amicable Pair (5020, 5564): σ(5020) = σ(5564) = 10584 (Classical amicable pair (5020, 5564)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 5020, d = 5020 + 5564) ∧ (∑ d ∈ Nat.divisors 5564, d = 5020 + 5564) ∧ (5020 : ℝ) ≤ C

theorem target_bound : target_pred (5020) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
