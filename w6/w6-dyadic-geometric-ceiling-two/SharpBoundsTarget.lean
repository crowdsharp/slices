/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-dyadic-geometric-ceiling-two/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Dyadic Geometric Series Supremum (∑_{k=0}^n 2^{−k} ≤ C = 2) (`w6-dyadic-geometric-ceiling-two`):
    Exact supremum 2 of the dyadic geometric partial sums 2 − 2^{−n}. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k) ≤ C

private theorem dyadic_partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k) = 2 - ((1 : ℝ) / 2) ^ n := by
  have h := geom_sum_mul_neg ((1 : ℝ) / 2) (n + 1)
  rw [pow_succ] at h
  linarith

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, fun n => ?_⟩
  rw [dyadic_partial_sum]
  exact sub_le_self _ (by positivity)

end SharpBounds

#print axioms SharpBounds.target_bound
