/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-kalman-blue-3sensor-var-1-13-16/ (exclude .lake/) -/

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

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-kalman-blue-3sensor-var-1-13-16` — Filtering & Statistics · Kalman / BLUE Sensor Fusion):
    Gauss–Markov–Kalman Three-Sensor Minimum Posterior Variance for Noise (1, 13, 16).
    Exact Cramér–Rao / Gauss–Markov minimum posterior variance (1/1+1/13+1/16)⁻¹ = 208/237 for fusing three independent unbiased measurements of variances (1, 13, 16). -/
def target_pred (C : ℝ) : Prop :=
  ∀ w₀ w₁ w₂ : ℝ,
    w₀ + w₁ + w₂ = 1 →
    C ≤ (1 : ℝ) * w₀ ^ 2 + (13 : ℝ) * w₁ ^ 2 + (16 : ℝ) * w₂ ^ 2

theorem target_bound : target_pred (208/237) := by
  intro w₀ w₁ w₂ hw
  simpa only [show (1:ℝ)*13*16/(1*13+13*16+16*1) = 208/237 by norm_num] using
    three_sensor_variance 1 13 16 w₀ w₁ w₂ (by norm_num) (by norm_num) (by norm_num) hw

end SharpBounds

#print axioms SharpBounds.target_bound
