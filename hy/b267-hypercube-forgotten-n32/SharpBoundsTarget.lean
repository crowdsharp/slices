import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hy/b267-hypercube-forgotten-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Hypercube Q_d Forgotten Index F(Q_d) at n = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((32 : ℝ) ^ 3) * ((2 : ℝ) ^ 32))

theorem target_bound : target_pred (140737488355328) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
