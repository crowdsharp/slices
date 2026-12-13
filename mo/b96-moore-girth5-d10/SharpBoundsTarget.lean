/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b96-moore-girth5-d10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Moore Lower Bound for (10, 5)-Cage ≥ C (Exact 101) (Girth-5 d-regular Moore bound at degree d = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + 10 + 10 * (10 - 1) : ℕ) : ℝ) ∧ (1 + 10 + 10 * (10 - 1) = 10 ^ 2 + 1)

theorem target_bound : target_pred 101 := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
