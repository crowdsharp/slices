import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pn/b373-pn-zagreb1-n27/ (exclude .lake/) -/


namespace SharpBounds

/-- Path Graph P_n First Zagreb Index M₁(P_n) at n = 27 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * (27 : ℝ) - 6)

theorem target_bound : target_pred (102) := by
  have exactValue : ((4 * (27 : ℝ) - 6) : ℝ) = (102 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (102 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
