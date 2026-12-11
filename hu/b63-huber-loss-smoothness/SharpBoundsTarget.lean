/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b63-huber-loss-smoothness/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Huber loss quadratic domination: `(if |x| ≤ 1 then x^2 / 2 else |x| - 1/2) ≤ C * (x^2 / 2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, (if |x| ≤ 1 then x ^ 2 / 2 else |x| - (1 : ℝ) / 2) ≤ C * (x ^ 2 / 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x
  rw [one_mul]
  split
  · exact le_rfl
  · have h := sq_nonneg (|x| - 1)
    nlinarith only [h, sq_abs x]

#print axioms target_bound

end SharpBounds
