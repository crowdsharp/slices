import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors

namespace SharpBounds

/-- Amicable Pair (6232, 6368): σ(6232) = σ(6368) = 12600 (Classical amicable pair (6232, 6368)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 6232, d = 6232 + 6368) ∧ (∑ d ∈ Nat.divisors 6368, d = 6232 + 6368) ∧ (6232 : ℝ) ≤ C

theorem target_bound : target_pred (6232) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
