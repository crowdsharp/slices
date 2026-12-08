/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/di/b35-dirichlet-divisor-sum-100-exact-482/ (exclude .lake/) -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Summatory Divisor Value D(100) = ∑_{n=1}^{100} d(n) = C (`sum_{n=1}^{100} d(n) = C = 482`). -/
def target_pred (C : ℝ) : Prop :=
  ((Finset.Icc 1 100).sum (fun n => n.divisors.card) : ℝ) = C

end SharpBounds

namespace SharpBounds

-- Reuse the exact equality proved in the Stage 1 lower-bound slice.
set_option maxRecDepth 4000 in
theorem divisor_sum_100 : (∑ n ∈ Finset.Icc 1 100, n.divisors.card) = 482 := by
  decide

theorem target_bound : target_pred 482 := by
  unfold target_pred
  rw [← Nat.cast_sum, divisor_sum_100]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound
