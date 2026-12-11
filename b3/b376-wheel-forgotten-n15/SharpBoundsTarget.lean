/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wh/b376-wheel-forgotten-n15/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n Forgotten Index F(W_n) at n = 15 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((15 : ℝ) ^ 3) + 27 * (15 : ℝ))

theorem target_bound : target_pred 3780 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
