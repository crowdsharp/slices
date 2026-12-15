import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors

namespace SharpBounds

/-- Amicable Pair (10744, 10856): σ(10744) = σ(10856) = 21600 (Classical amicable pair (10744, 10856)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 10744, d = 10744 + 10856) ∧ (∑ d ∈ Nat.divisors 10856, d = 10744 + 10856) ∧ (10744 : ℝ) ≤ C

theorem target_bound : target_pred (10744) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
