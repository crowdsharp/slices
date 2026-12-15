import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b261-prism-zagreb2-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Prism Graph Y_n Second Zagreb Index M₂(Y_n) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (27 * (34 : ℝ))

theorem target_bound : target_pred (918) := by
  have exactValue : ((27 * (34 : ℝ)) : ℝ) = (918 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (918 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
