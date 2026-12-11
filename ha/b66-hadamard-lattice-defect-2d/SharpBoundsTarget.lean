import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b66-hadamard-lattice-defect-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D lattice Hadamard inequality: `|u1*v2 - u2*v1| ≤ C * √(u1^2 + u2^2) * √(v1^2 + v2^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u1 u2 v1 v2 : ℝ,
    |u1 * v2 - u2 * v1| ≤ C * Real.sqrt (u1 ^ 2 + u2 ^ 2) * Real.sqrt (v1 ^ 2 + v2 ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro u1 u2 v1 v2
  have hu : 0 ≤ u1 ^ 2 + u2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [one_mul, ← Real.sqrt_mul hu]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [sq_nonneg (u1 * v1 + u2 * v2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
