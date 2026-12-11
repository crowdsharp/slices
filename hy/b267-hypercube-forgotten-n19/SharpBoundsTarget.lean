/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hy/b267-hypercube-forgotten-n19/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_d Forgotten Index F(Q_d) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((19 : ℝ) ^ 3) * ((2 : ℝ) ^ 19))

theorem target_bound : target_pred 3596091392 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
