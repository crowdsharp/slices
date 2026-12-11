/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b62-sobolev-1d-embedding-discrete/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Discrete 1D Sobolev `L∞ ≤ C * H¹` embedding on 2 interior nodes (`C = 2/3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 : ℝ,
    max (x1 ^ 2) (x2 ^ 2) ≤ C * (x1 ^ 2 + (x2 - x1) ^ 2 + x2 ^ 2)

theorem target_bound : target_pred (2 / 3) := by
  refine ⟨by norm_num, ?_⟩
  intro x1 x2
  apply max_le
  · nlinarith only [sq_nonneg (x1 - 2 * x2)]
  · nlinarith only [sq_nonneg (2 * x1 - x2)]

#print axioms target_bound

end SharpBounds
