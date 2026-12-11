/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/my/b63-myerson-reserve-uniform/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Myerson optimal revenue for a single `Uniform[0, 1]` buyer: `∃ r ∈ [0, 1], C ≤ r * (1 - r)` (`C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ C ≤ r * (1 - r)

theorem target_bound : target_pred (1/4) := by
  exact ⟨1/2, by norm_num, by norm_num, by norm_num⟩

#print axioms target_bound

end SharpBounds
