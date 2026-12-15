import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sh/b169-shearer-lll-d25/ (exclude .lake/) -/


namespace SharpBounds

/-- Shearer–LLL Critical Threshold p_c(25) (degree d = 25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((25 - 1) ^ (25 - 1) : ℕ) : ℝ) / ((25 ^ 25 : ℕ) : ℝ)

theorem target_bound : target_pred (15016529869/1000000000000) := by
  unfold target_pred
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
