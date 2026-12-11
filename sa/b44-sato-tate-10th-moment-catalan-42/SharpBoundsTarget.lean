/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b44-sato-tate-10th-moment-catalan-42/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Sato–Tate 10th Semicircle Moment (2 / π) ∫₀^π (2 cos θ)¹⁰ sin² θ dθ ≤ C (Catalan Number C₅ = 42) (`(2 / pi) * int_0^pi (2 * cos theta)^10 * sin^2 theta d theta <= C  (64 -> sharp 42)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := (2 / Real.pi) * (∫ θ in Set.Icc (0 : ℝ) Real.pi, (2 * Real.cos θ) ^ 10 * (Real.sin θ) ^ 2)
  u ≤ C

private theorem cosine_recurrence (n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (n + 2)) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ n) := by
  rw [integral_cos_pow]
  simp [Real.sin_pi]

private theorem moment_value :
    (2 / Real.pi) * (∫ x in (0 : ℝ)..Real.pi, (2 * Real.cos x) ^ 10 * Real.sin x ^ 2) = 42 := by
  have hfun : (fun x : ℝ => (2 * Real.cos x) ^ 10 * Real.sin x ^ 2) =
      fun x => (2 : ℝ) ^ 10 * (Real.cos x ^ 10 - Real.cos x ^ 12) := by
    funext x
    rw [Real.sin_sq]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · have h2 := cosine_recurrence 0
    have h4 := cosine_recurrence 2
    have h6 := cosine_recurrence 4
    have h8 := cosine_recurrence 6
    have h10 := cosine_recurrence 8
    have h12 := cosine_recurrence 10
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, zero_add] at h2 h4 h6 h8 h10 h12
    rw [h12, h10, h8, h6, h4, h2]
    simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
    ring
  · exact (Real.continuous_cos.pow _).intervalIntegrable _ _
  · exact (Real.continuous_cos.pow _).intervalIntegrable _ _

theorem target_bound : target_pred 42 := by
  unfold target_pred
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact moment_value.le

#print axioms target_bound

end SharpBounds
