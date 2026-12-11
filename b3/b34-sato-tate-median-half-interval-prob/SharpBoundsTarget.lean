/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b34-sato-tate-median-half-interval-prob/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Exact Sato–Tate Asymptotic Proportion of Primes With Positive Normalized Trace a_p / (2√p) ∈ [0, 1] (`(2 / pi) * integral_{0}^{pi/2} sin^2(theta) d_theta = C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  (2 / Real.pi) * (∫ θ in Set.Icc (0 : ℝ) (Real.pi / 2), (Real.sin θ) ^ 2) = C

theorem target_bound : target_pred (1/2) := by
  unfold target_pred
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (Real.pi / 2) by positivity),
    integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, Real.cos_pi_div_two, zero_mul, mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms target_bound

end SharpBounds
