/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b377-fan-zagreb2-n8/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fan Graph F_n Second Zagreb Index M₂(F_n) at n = 8 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * ((8 : ℝ) ^ 2) + 7 * (8 : ℝ) - 14)

theorem target_bound : target_pred 234 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
