import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fa/b377-fan-zagreb2-n22/ (exclude .lake/) -/


namespace SharpBounds

/-- Fan Graph F_n Second Zagreb Index M₂(F_n) at n = 22 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * ((22 : ℝ) ^ 2) + 7 * (22 : ℝ) - 14)

theorem target_bound : target_pred (1592) := by
  have exactValue : ((3 * ((22 : ℝ) ^ 2) + 7 * (22 : ℝ) - 14) : ℝ) = (1592 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (1592 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
