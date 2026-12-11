import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b74-hadamard-det-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 Hadamard determinant inequality: `(a*d - b*c)^2 ≤ C * (a^2 + c^2) * (b^2 + d^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ, (a * d - b * c) ^ 2 ≤ C * (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2)

theorem target_bound : target_pred (1) := by
  intro a b c d
  nlinarith only [sq_nonneg (a*b+c*d)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
