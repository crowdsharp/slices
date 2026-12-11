/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b40-major-arc-singular-series-odd-min-q5/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimum Truncated {3, 5}-Euler Factor of the Ternary Goldbach Singular Series Over Odd N ≥ C (`min_{N odd} prod_{p in {3,5}} (if p | N then 1 + 1/(p-1)^3 else 1 - 1/(p-1)^2) >= C  (5/8 = 0.625 -> 45/64)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, N % 2 = 1 → C ≤ ((if 3 ∣ N then (1 : ℝ) + 1 / 8 else (1 : ℝ) - 1 / 4) * (if 5 ∣ N then (1 : ℝ) + 1 / 64 else (1 : ℝ) - 1 / 16))

end SharpBounds


namespace SharpBounds

theorem target_bound : target_pred (45 / 64) := by
  intro N _
  by_cases h3 : 3 ∣ N <;> by_cases h5 : 5 ∣ N <;> norm_num [h3, h5]

end SharpBounds

#print axioms SharpBounds.target_bound
