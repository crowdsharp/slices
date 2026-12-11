/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b170-catalan-beta2-2n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Catalan β(2) Partial Sum (20 Terms) (2N = 20 terms). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range 20, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 2)

theorem target_bound : target_pred (25526454212104235663244470816 / 27877848198120595102703900625) := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
