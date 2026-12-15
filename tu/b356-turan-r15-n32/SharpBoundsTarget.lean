import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b356-turan-r15-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete 15-Partite Turán Edges t_15(15n) at n = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((105 : ℝ) * ((32 : ℝ) ^ 2))

theorem target_bound : target_pred (107520) := by
  have exactValue : (((105 : ℝ) * ((32 : ℝ) ^ 2)) : ℝ) = (107520 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (107520 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
