import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b156-turan-n40-r5/ (exclude .lake/) -/


namespace SharpBounds

/-- Turán Graph Edge Ceiling e(T(40, 5)) (n = 40, K_{6}-free). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((((5 - 1) * 40 ^ 2) / (2 * 5)) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (640) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
