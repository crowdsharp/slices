import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bo/b262-book-zagreb1-n23/ (exclude .lake/) -/


namespace SharpBounds

/-- Book Graph B_n First Zagreb Index M₁(B_n) at n = 23 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * (((23 : ℝ) + 1) ^ 2) + 8 * (23 : ℝ))

theorem target_bound : target_pred (1336) := by
  have exactValue : ((2 * (((23 : ℝ) + 1) ^ 2) + 8 * (23 : ℝ)) : ℝ) = (1336 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (1336 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
