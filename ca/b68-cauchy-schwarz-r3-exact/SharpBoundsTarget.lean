import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b68-cauchy-schwarz-r3-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- 3D Euclidean Cauchy–Schwarz inequality (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 x2 x3 y1 y2 y3 : ℝ,
    (x1*y1 + x2*y2 + x3*y3) ^ 2 ≤ C * (x1^2 + x2^2 + x3^2) * (y1^2 + y2^2 + y3^2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃
  rw [one_mul]
  nlinarith only [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
    sq_nonneg (x₂ * y₃ - x₃ * y₂)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
