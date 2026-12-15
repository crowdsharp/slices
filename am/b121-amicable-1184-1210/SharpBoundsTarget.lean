import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors

namespace SharpBounds

/-- Amicable Pair (1184, 1210): σ(1184) = σ(1210) = 2394 (Classical amicable pair (1184, 1210)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 1184, d = 1184 + 1210) ∧ (∑ d ∈ Nat.divisors 1210, d = 1184 + 1210) ∧ (1184 : ℝ) ≤ C

theorem target_bound : target_pred (1184) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
