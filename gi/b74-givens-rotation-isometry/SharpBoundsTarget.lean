import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gi/b74-givens-rotation-isometry/ (exclude .lake/) -/


namespace SharpBounds

/-- Givens rotation preserves Euclidean squared norm: `‖G(θ)(x,y)‖² ≤ C * (x² + y²)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ θ x y : ℝ,
    (x * Real.cos θ - y * Real.sin θ) ^ 2 + (x * Real.sin θ + y * Real.cos θ) ^ 2
      ≤ C * (x ^ 2 + y ^ 2)

theorem target_bound : target_pred (1) := by
  intro θ x y
  rw [one_mul]
  apply le_of_eq
  linear_combination (x^2+y^2)*Real.sin_sq_add_cos_sq θ

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
