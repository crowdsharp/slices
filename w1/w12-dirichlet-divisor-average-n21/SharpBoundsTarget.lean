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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-dirichlet-divisor-average-n21/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-dirichlet-divisor-average-n21` — Analytic Number Theory · Dirichlet Divisor Problem):
    Dirichlet Hyperbola Mean Divisor-Count Constant D(21)/21 on [1, 21].
    Exact Dirichlet average divisor density D(21)/21 = 70/21 = 10/3, strictly sharpening the unrounded harmonic upper bound H_21 = 18858053/5173168. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∑ n ∈ Finset.Icc 1 21, ((Nat.divisors n).card : ℝ)) ≤ C * (21 : ℝ)

theorem target_bound : target_pred (10/3) := by
  have h21 : (∑ d ∈ Finset.Icc (1 : ℕ) 21, (Nat.divisors d).card) = 70 := by decide
  constructor
  · norm_num
  · rw [← Nat.cast_sum, h21]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
