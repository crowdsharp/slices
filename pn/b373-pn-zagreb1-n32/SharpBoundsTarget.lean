import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pn/b373-pn-zagreb1-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Path Graph P_n First Zagreb Index M₁(P_n) at n = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * (32 : ℝ) - 6)

theorem target_bound : target_pred (122) := by
  have exactValue : ((4 * (32 : ℝ) - 6) : ℝ) = (122 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (122 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
