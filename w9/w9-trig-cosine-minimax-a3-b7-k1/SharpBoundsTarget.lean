import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-trig-cosine-minimax-a3-b7-k1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-trig-cosine-minimax-a3-b7-k1` — Harmonic Analysis · Trigonometric Polynomial Extremals):
    Two-Harmonic Trigonometric Cosine Minimax Floor Constant for 3 cos(1θ) + 7 cos(2θ).
    Exact uniform negative-lobe bound for 3 cos(1θ) + 7 cos(2θ): completing the Chebyshev square cos(2x) = 2cos²(x) − 1 yields sharp constant b + a²/(8b) = 401/56 < triangle bound a + b = 10. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ θ : ℝ,
    -((3 : ℝ) * Real.cos ((1 : ℝ) * θ) + (7 : ℝ) * Real.cos ((2 : ℝ) * θ)) ≤ C

theorem target_bound : target_pred (401/56) := by
  refine ⟨by norm_num, ?_⟩
  intro θ
  simp only [one_mul, Real.cos_two_mul]
  nlinarith only [sq_nonneg (Real.cos θ + (3/28 : ℝ))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
