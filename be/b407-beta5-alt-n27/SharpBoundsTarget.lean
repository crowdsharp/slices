import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b407-beta5-alt-n27/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(5) Partial Sums (n = 27) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 27, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 5))

theorem target_bound : target_pred (9961578291604639/10000000000000000) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
