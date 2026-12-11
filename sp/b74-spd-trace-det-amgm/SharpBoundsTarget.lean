import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b74-spd-trace-det-amgm/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 SPD trace-determinant inequality: `4 * l1 * l2 ≤ C * (l1 + l2)^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → 4 * l₁ * l₂ ≤ C * (l₁ + l₂) ^ 2

theorem target_bound : target_pred (1) := by
  intro a b _ _
  nlinarith only [sq_nonneg (a-b)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
