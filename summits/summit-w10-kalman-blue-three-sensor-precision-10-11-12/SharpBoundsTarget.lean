/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w10-kalman-blue-three-sensor-precision-10-11-12`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w10-kalman-blue-three-sensor-precision-10-11-12/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w10-kalman-blue-three-sensor-precision-10-11-12`, `S-1950`):
    Gauss–Markov–Kalman Exact Three-Sensor Inverse-Variance Fusion Theorem (10, 11, 12).
    Proves that every unbiased linear combination w₀ + w₁ + w₂ = 1 of three independent sensors with variances (10, 11, 12) has MSE at least (1/10 + 1/11 + 1/12)⁻¹ = 660/181.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w10-kalman-blue-three-sensor-precision-10-11-12/`. -/
def target_conjecture : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    ((660 : ℝ) / (181 : ℝ)) ≤ (10 : ℝ) * w₀ ^ 2 + (11 : ℝ) * w₁ ^ 2 + (12 : ℝ) * w₂ ^ 2

theorem target_theorem : target_conjecture := by
  intro w₀ w₁ w₂ h
  have hs : 0 ≤ (10 : ℝ) * (w₀ - 132 / 362) ^ 2 +
      (11 : ℝ) * (w₁ - 120 / 362) ^ 2 +
      (12 : ℝ) * (w₂ - 110 / 362) ^ 2 := by positivity
  nlinarith only [h, hs]

#print axioms target_theorem

end SharpBounds
