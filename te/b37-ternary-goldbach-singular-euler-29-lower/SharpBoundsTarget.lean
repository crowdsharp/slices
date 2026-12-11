/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under te/b37-ternary-goldbach-singular-euler-29-lower/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Ternary Goldbach Singular-Series Euler Prefix ∏_{3≤p≤29} (1 + 1/(p−1)³) ≥ C (`prod_{3 <= p <= 29 prime} (1 + 1 / (p - 1)^3) >= C  (1.1503189...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 29).filter Nat.Prime).prod (fun p => (1 : ℝ) + 1 / (((p : ℝ) - 1) ^ 3)))

end SharpBounds


namespace SharpBounds

private theorem primeList :
    ((Finset.Icc 3 29).filter Nat.Prime) = {3, 5, 7, 11, 13, 17, 19, 23, 29} := by
  decide

theorem target_bound : target_pred (11503189 / 10000000) := by
  unfold target_pred
  rw [primeList]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
