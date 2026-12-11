/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w10-kalman-blue-three-sensor-precision-5-6-7`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w10-kalman-blue-three-sensor-precision-5-6-7/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- @donor: precision-weighted-three-sensor-bound | Sharp variance lower bound for three positive variances and weights summing to one. -/
private theorem three_sensor_variance (a b c w₀ w₁ w₂ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : w₀+w₁+w₂ = 1) :
    a*b*c/(a*b+b*c+c*a) ≤ a*w₀^2+b*w₁^2+c*w₂^2 := by
  have hp : 0 < a*b+b*c+c*a := by positivity
  apply (div_le_iff₀ hp).2
  have h0 : 0 ≤ c*(a*w₀-b*w₁)^2 := mul_nonneg hc.le (sq_nonneg _)
  have h1 : 0 ≤ a*(b*w₁-c*w₂)^2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ b*(c*w₂-a*w₀)^2 := mul_nonneg hb.le (sq_nonneg _)
  calc
    a*b*c = a*b*c*(w₀+w₁+w₂)^2 := by rw [hw, one_pow, mul_one]
    _ ≤ _ := by nlinarith only [h0,h1,h2]

example (w₀ w₁ w₂ : ℝ) (hw : w₀+w₁+w₂ = 1) :
    (6:ℝ)/11 ≤ w₀^2+2*w₁^2+3*w₂^2 := by
  have h := three_sensor_variance 1 2 3 w₀ w₁ w₂ (by norm_num) (by norm_num) (by norm_num) hw
  norm_num at h
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w10-kalman-blue-three-sensor-precision-5-6-7`, `S-1945`):
    Gauss–Markov–Kalman Exact Three-Sensor Inverse-Variance Fusion Theorem (5, 6, 7).
    Proves that every unbiased linear combination w₀ + w₁ + w₂ = 1 of three independent sensors with variances (5, 6, 7) has MSE at least (1/5 + 1/6 + 1/7)⁻¹ = 210/107.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w10-kalman-blue-three-sensor-precision-5-6-7/`. -/
def target_conjecture : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    ((210 : ℝ) / (107 : ℝ)) ≤ (5 : ℝ) * w₀ ^ 2 + (6 : ℝ) * w₁ ^ 2 + (7 : ℝ) * w₂ ^ 2

theorem target_theorem : target_conjecture := by
  intro w₀ w₁ w₂ hw
  simpa only [show (5:ℝ)*6*7/(5*6+6*7+7*5) = 210/107 by norm_num] using
    three_sensor_variance 5 6 7 w₀ w₁ w₂ (by norm_num) (by norm_num) (by norm_num) hw

end SharpBounds

#print axioms SharpBounds.target_theorem
