/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b32-divisor-sum-d2-exact-100/ (or sharded slices/di/b32-divisor-sum-d2-exact-100/; exclude .lake/) -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified lower bound `C` on `D(100) = ∑_{n=1}^{100} d(n)` (`C = 482` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ n ∈ Finset.Icc 1 100, (n.divisors.card : ℝ))

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem divisor_sum_100 : (∑ n ∈ Finset.Icc 1 100, n.divisors.card) = 482 := by
  decide

theorem target_bound : target_pred 482 := by
  unfold target_pred
  rw [← Nat.cast_sum, divisor_sum_100]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
