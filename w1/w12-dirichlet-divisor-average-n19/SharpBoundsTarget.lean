import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-dirichlet-divisor-average-n19/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-dirichlet-divisor-average-n19` — Analytic Number Theory · Dirichlet Divisor Problem):
    Dirichlet Hyperbola Mean Divisor-Count Constant D(19)/19 on [1, 19].
    Exact Dirichlet average divisor density D(19)/19 = 60/19 = 60/19, strictly sharpening the unrounded harmonic upper bound H_19 = 275295799/77597520. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∑ n ∈ Finset.Icc 1 19, ((Nat.divisors n).card : ℝ)) ≤ C * (19 : ℝ)

theorem target_bound : target_pred (60/19) := by
  have h19 : (∑ d ∈ Finset.Icc (1 : ℕ) 19, (Nat.divisors d).card) = 60 := by decide
  constructor
  · norm_num
  · rw [← Nat.cast_sum, h19]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
