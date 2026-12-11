/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b170-dirichlet-beta3-2n14/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sum (14 Terms) (2N = 14 terms). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range 14, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 3)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (122544587311998581581480607662/126474981914257994662754484375) := by
  norm_num [target_pred, Finset.sum_range_succ]

#print axioms target_bound

end SharpBounds
