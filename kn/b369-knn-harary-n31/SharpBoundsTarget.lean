import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kn/b369-knn-harary-n31/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete Bipartite K_{n,n} Harary Index H_a(K_{n,n}) at n = 31 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 * ((31 : ℝ) ^ 2) - (31 : ℝ)) / 2)

theorem target_bound : target_pred (1426) := by
  have exactValue : (((3 * ((31 : ℝ) ^ 2) - (31 : ℝ)) / 2) : ℝ) = (1426 : ℝ) := by norm_num
  simpa only [target_pred, exactValue] using (le_refl (1426 : ℝ))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
