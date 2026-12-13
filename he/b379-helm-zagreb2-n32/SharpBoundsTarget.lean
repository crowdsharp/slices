import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b379-helm-zagreb2-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) at n = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((32 : ℝ) ^ 2) + 20 * (32 : ℝ))

theorem target_bound : target_pred (4736) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
