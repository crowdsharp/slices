/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b179-cantelli-lam-17-over-2/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cantelli One-Sided Tail Ceiling at λ = 17/2 (λ = 17/2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) / (1 + ((17 : ℝ) / 2) ^ 2) ≤ C

theorem target_bound : target_pred (4 / 293) := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
