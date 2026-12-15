import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b249-helm-zagreb1-n29/ (exclude .lake/) -/


namespace SharpBounds

/-- Helm Graph H_n First Zagreb Index M₁(H_n) at n = 29 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((29 : ℝ) ^ 2 + 17 * (29 : ℝ))

theorem target_bound : target_pred (1334) := by
  have exactValue : (((29 : ℝ) ^ 2 + 17 * (29 : ℝ)) : ℝ) = (1334 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (1334 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
