import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-kalman-blue-3sensor-var-1-1-9/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-kalman-blue-3sensor-var-1-1-9` — Filtering & Statistics · Kalman / BLUE Sensor Fusion):
    Gauss–Markov–Kalman Three-Sensor Minimum Posterior Variance for Noise (1, 1, 9).
    Exact Cramér–Rao / Gauss–Markov minimum posterior variance (1/1+1/1+1/9)⁻¹ = 9/19 for fusing three independent unbiased measurements of variances (1, 1, 9). -/
def target_pred (C : ℝ) : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    C ≤ (1 : ℝ) * w₀ ^ 2 + (1 : ℝ) * w₁ ^ 2 + (9 : ℝ) * w₂ ^ 2

theorem target_bound : target_pred (9/19) := by
  intro w0 w1 w2 hmass
  have h0 := mul_nonneg (show 0 ≤ (1 : ℝ) by norm_num) (sq_nonneg (w0 - (9/19 : ℝ)))
  have h1 := mul_nonneg (show 0 ≤ (1 : ℝ) by norm_num) (sq_nonneg (w1 - (9/19 : ℝ)))
  have h2 := mul_nonneg (show 0 ≤ (9 : ℝ) by norm_num) (sq_nonneg (w2 - (1/19 : ℝ)))
  nlinarith only [hmass, h0, h1, h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
