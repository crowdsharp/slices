/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b32-romanoff-count-le-200/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Certified count `≥ C` of odd integers `n ∈ [5, 199]` expressible as `p + 2^k` (`k ≥ 1`; `C = 96` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 5 199).filter (fun n =>
    Odd n ∧ ∃ p ≤ n, Nat.Prime p ∧ ∃ k ≤ 8, 1 ≤ k ∧ p + 2 ^ k = n)).card : ℝ)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred 96 := by
  have h : 96 ≤ ((Finset.Icc 5 199).filter (fun n =>
      Odd n ∧ ∃ p ≤ n, Nat.Prime p ∧ ∃ k ≤ 8, 1 ≤ k ∧ p + 2 ^ k = n)).card := by
    decide +kernel
  unfold target_pred
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
