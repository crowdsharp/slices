/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w10-kalman-blue-three-sensor-precision-1-2-3`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w10-kalman-blue-three-sensor-precision-1-2-3/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w10-kalman-blue-three-sensor-precision-1-2-3`, `S-1941`):
    Gauss–Markov–Kalman Exact Three-Sensor Inverse-Variance Fusion Theorem (1, 2, 3).
    Proves that every unbiased linear combination w₀ + w₁ + w₂ = 1 of three independent sensors with variances (1, 2, 3) has MSE at least (1/1 + 1/2 + 1/3)⁻¹ = 6/11.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w10-kalman-blue-three-sensor-precision-1-2-3/`. -/
def target_conjecture : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    ((6 : ℝ) / (11 : ℝ)) ≤ (1 : ℝ) * w₀ ^ 2 + (2 : ℝ) * w₁ ^ 2 + (3 : ℝ) * w₂ ^ 2

theorem target_theorem : target_conjecture := by
  intro w₀ w₁ w₂ h
  have hs : 0 ≤ (1 : ℝ) * (w₀ - 6 / 11) ^ 2 +
      (2 : ℝ) * (w₁ - 3 / 11) ^ 2 +
      (3 : ℝ) * (w₂ - 2 / 11) ^ 2 := by positivity
  nlinarith only [h, hs]

#print axioms target_theorem

end SharpBounds
