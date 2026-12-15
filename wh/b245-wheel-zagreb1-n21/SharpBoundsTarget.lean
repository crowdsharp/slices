import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wh/b245-wheel-zagreb1-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Wheel Graph W_n First Zagreb Index M₁(W_n) at n = 21 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((21 : ℝ) * ((21 : ℝ) + 9))

theorem target_bound : target_pred (630) := by
  have exactValue : (((21 : ℝ) * ((21 : ℝ) + 9)) : ℝ) = (630 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (630 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
