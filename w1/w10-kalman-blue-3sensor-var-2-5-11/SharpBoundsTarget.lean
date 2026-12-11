/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-kalman-blue-3sensor-var-2-5-11/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-kalman-blue-3sensor-var-2-5-11` — Filtering & Statistics · Kalman / BLUE Sensor Fusion):
    Gauss–Markov–Kalman Three-Sensor Minimum Posterior Variance for Noise (2, 5, 11).
    Exact Cramér–Rao / Gauss–Markov minimum posterior variance (1/2+1/5+1/11)⁻¹ = 110/87 for fusing three independent unbiased measurements of variances (2, 5, 11). -/
def target_pred (C : ℝ) : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    C ≤ (2 : ℝ) * w₀ ^ 2 + (5 : ℝ) * w₁ ^ 2 + (11 : ℝ) * w₂ ^ 2

theorem target_bound : target_pred (110 / 87) := by
  intro w₀ w₁ w₂ h
  have hs : 0 ≤ (2 : ℝ) * (w₀ - 55 / 87) ^ 2 +
      (5 : ℝ) * (w₁ - 22 / 87) ^ 2 +
      (11 : ℝ) * (w₂ - 10 / 87) ^ 2 := by positivity
  nlinarith only [h, hs]

#print axioms target_bound

end SharpBounds
