import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b80-lipschitz-sin-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Global Lipschitz constant of `Real.sin`: `∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ C * |x - y|` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ C * |x - y|

theorem target_bound : target_pred (1) := by
  intro x y
  rw [one_mul]
  exact Real.abs_sin_sub_sin_le x y

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
