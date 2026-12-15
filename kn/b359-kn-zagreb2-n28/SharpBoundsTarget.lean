import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kn/b359-kn-zagreb2-n28/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete Graph K_n Second Zagreb Index M₂(K_n) at n = 28 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((28 : ℝ) * (((28 : ℝ) - 1) ^ 3) / 2)

theorem target_bound : target_pred (275562) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
