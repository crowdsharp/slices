/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b63-simplex-projection-contraction/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Projection onto `[0, 1]` is 1-Lipschitz: `|min 1 (max 0 x) - min 1 (max 0 y)| ≤ C * |x - y|` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, |min 1 (max 0 x) - min 1 (max 0 y)| ≤ C * |x - y|

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x y
  rw [one_mul]
  have h₁ : |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))]
      using abs_max_sub_max_le_max (0 : ℝ) x 0 y
  have h₂ : |min 1 (max 0 x) - min 1 (max 0 y)| ≤ |max 0 x - max 0 y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 x - max 0 y))]
      using abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
  exact h₂.trans h₁

#print axioms target_bound

end SharpBounds
