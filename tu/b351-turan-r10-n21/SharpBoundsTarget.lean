import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b351-turan-r10-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete 10-Partite Turán Edges t_10(10n) at n = 21 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((45 : ℝ) * ((21 : ℝ) ^ 2))

theorem target_bound : target_pred (19845) := by
  have exactValue : (((45 : ℝ) * ((21 : ℝ) ^ 2)) : ℝ) = (19845 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (19845 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
