import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b244-turan-r8-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete 8-Partite Turán Edges t₈(8n) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (28 * ((34 : ℝ) ^ 2))

theorem target_bound : target_pred (32368) := by
  have exactValue : ((28 * ((34 : ℝ) ^ 2)) : ℝ) = (32368 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (32368 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
