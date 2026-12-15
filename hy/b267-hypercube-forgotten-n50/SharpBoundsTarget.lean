import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hy/b267-hypercube-forgotten-n50/ (exclude .lake/) -/


namespace SharpBounds

/-- Hypercube Q_d Forgotten Index F(Q_d) at n = 50 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((50 : ℝ) ^ 3) * ((2 : ℝ) ^ 50))

theorem target_bound : target_pred (140737488355328000000) := by
  unfold target_pred
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
