import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b71-complex-cos-growth/ (exclude .lake/) -/


namespace SharpBounds

/-- Complex cosine growth bound: `√((cos x)^2 + (sinh y)^2) ≤ C * cosh y` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, Real.sqrt ((Real.cos x) ^ 2 + (Real.sinh y) ^ 2) ≤ C * Real.cosh y

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro x y
  rw [one_mul]
  refine Real.sqrt_le_iff.2 ⟨(Real.cosh_pos y).le, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.cosh_sq_sub_sinh_sq y,
    sq_nonneg (Real.sin x)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
