/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b170-catalan-beta2-2n30/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Catalan β(2) Partial Sum (30 Terms) (2N = 30 terms). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range 30, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 2)

theorem target_bound : target_pred (7635405471004878144418821981555707173539705496 / 8337171720575410182277010905850692843781356875) := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
