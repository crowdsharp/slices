import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b74-householder-reflection-isometry/ (exclude .lake/) -/


namespace SharpBounds

/-- Planar Householder reflection preserves 2-norm: `‖u‖² = 1 → ‖x - 2(u·x)u‖² ≤ C * ‖x‖²` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u₁ u₂ x₁ x₂ : ℝ, u₁ ^ 2 + u₂ ^ 2 = 1 →
    let d := u₁ * x₁ + u₂ * x₂
    (x₁ - 2 * d * u₁) ^ 2 + (x₂ - 2 * d * u₂) ^ 2 ≤ C * (x₁ ^ 2 + x₂ ^ 2)

theorem target_bound : target_pred (1) := by
  intro a b x y hu
  dsimp only
  rw [one_mul]
  apply le_of_eq
  linear_combination 4*(a*x+b*y)^2*hu

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
