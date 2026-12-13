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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-dirichlet-divisor-average-n17/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-dirichlet-divisor-average-n17` — Analytic Number Theory · Dirichlet Divisor Problem):
    Dirichlet Hyperbola Mean Divisor-Count Constant D(17)/17 on [1, 17].
    Exact Dirichlet average divisor density D(17)/17 = 52/17 = 52/17, strictly sharpening the unrounded harmonic upper bound H_17 = 42142223/12252240. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∑ n ∈ Finset.Icc 1 17, ((Nat.divisors n).card : ℝ)) ≤ C * (17 : ℝ)

theorem target_bound : target_pred (52/17) := by
  have h17 : (∑ d ∈ Finset.Icc (1 : ℕ) 17, (Nat.divisors d).card) = 52 := by decide
  constructor
  · norm_num
  · rw [← Nat.cast_sum, h17]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
