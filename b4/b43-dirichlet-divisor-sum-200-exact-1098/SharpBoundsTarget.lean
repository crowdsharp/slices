/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/di/b43-dirichlet-divisor-sum-200-exact-1098/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Divisor Function D(200) = ∑_{n=1}^{200} d(n) = 2∑_{d≤14} ⌊200/d⌋ − 14² ≥ C (`D(200) = sum_{n=1..200} d(n) >= C  (1050 -> sharp 1098 vs 200*(ln 200 + 2*gamma - 1) = 1090.5)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 200).sum (fun d => 200 / d) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem floor_sum_200 : (∑ d ∈ Finset.Icc 1 200, 200 / d) = 1098 := by decide +kernel

theorem target_bound : target_pred 1098 := by
  unfold target_pred
  rw [floor_sum_200]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound
