/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b63-weak-minimax-ineq/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Weak minimax inequality for all 2×2 payoff matrices (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ,
    max (min a b) (min c d) ≤ C + min (max a c) (max b d)

theorem target_bound : target_pred (0) := by
  intro a b c d
  rw [zero_add]
  apply le_min <;> apply max_le
  · exact (min_le_left a b).trans (le_max_left a c)
  · exact (min_le_left c d).trans (le_max_right a c)
  · exact (min_le_right a b).trans (le_max_left b d)
  · exact (min_le_right c d).trans (le_max_right b d)

#print axioms target_bound

end SharpBounds
