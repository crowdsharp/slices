/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hy/b187-hypercube-mean-dist-q13/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_13 Average Pairwise Distance (dim d = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 * 2 ^ (13 - 1) : ℕ) : ℝ) / ((2 ^ 13 - 1 : ℕ) : ℝ)

theorem target_bound : target_pred (53248/8191) := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
