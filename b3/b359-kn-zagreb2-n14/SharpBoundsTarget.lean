/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b359-kn-zagreb2-n14/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Second Zagreb Index M₂(K_n) at n = 14 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((14 : ℝ) * (((14 : ℝ) - 1) ^ 3) / 2)

theorem target_bound : target_pred 15379 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
