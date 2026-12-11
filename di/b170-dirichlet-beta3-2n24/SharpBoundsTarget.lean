/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b170-dirichlet-beta3-2n24/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sum (24 Terms) (2N = 24 terms). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range 24, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 3)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (197375685045805382762296751227996236063676808455105001768/203702346498434084046946718063537589569905105819412390625) := by
  norm_num [target_pred, Finset.sum_range_succ]

#print axioms target_bound

end SharpBounds
