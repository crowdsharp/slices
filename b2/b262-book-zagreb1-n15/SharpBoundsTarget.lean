/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b262-book-zagreb1-n15/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Book Graph B_n First Zagreb Index M₁(B_n) at n = 15 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * (((15 : ℝ) + 1) ^ 2) + 8 * (15 : ℝ))

theorem target_bound : target_pred 632 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
