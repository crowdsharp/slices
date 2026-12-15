import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kn/b366-knn-forgotten-n33/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete Bipartite K_{n,n} Forgotten F(K_{n,n}) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * ((33 : ℝ) ^ 4))

theorem target_bound : target_pred (2371842) := by
  have exactValue : ((2 * ((33 : ℝ) ^ 4)) : ℝ) = (2371842 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (2371842 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
