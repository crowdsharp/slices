/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b170-catalan-beta2-2n22/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Catalan β(2) Partial Sum (22 Terms) (2N = 22 terms). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range 22, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 2)

theorem target_bound : target_pred (79345217140479094317168157867000904 / 86649063556104291959776080101705625) := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
