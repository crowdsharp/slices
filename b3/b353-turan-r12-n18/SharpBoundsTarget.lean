/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b353-turan-r12-n18/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 12-Partite Turán Edges t_12(12n) at n = 18 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((66 : ℝ) * ((18 : ℝ) ^ 2))

theorem target_bound : target_pred 21384 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
