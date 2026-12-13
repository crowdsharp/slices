import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b379-helm-zagreb2-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) at n = 21 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((21 : ℝ) ^ 2) + 20 * (21 : ℝ))

theorem target_bound : target_pred (2184) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
