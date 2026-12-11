module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24LangTrotterSatoTateMoment2Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24LangTrotterSatoTateMoment2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b24-lang-trotter-sato-tate-moment2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: the Sato–Tate semicircle second moment equals `C = 1`:
    `∫ θ in 0..π, (2 * cos θ)² * (2 / π) * (sin θ)² = 1`. -/
def B24LangTrotterSatoTateMoment2Bound (C : ℝ) : Prop :=
  (∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ) ^ 2 * ((2 / Real.pi) * (Real.sin θ) ^ 2)) ≤ C ∧
  C ≤ (∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ) ^ 2 * ((2 / Real.pi) * (Real.sin θ) ^ 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B24LangTrotterSatoTateMoment2Bound (1) := by
  unfold B24LangTrotterSatoTateMoment2Bound
  have hfun (t : ℝ) :
      (2 * Real.cos t)^2 * ((2 / Real.pi) * Real.sin t ^ 2) =
        (1/Real.pi) * (1 - Real.cos (t * 4)) := by
    rw [show t * 4 = 2 * (2 * t) by ring, Real.cos_two_mul]
    have hs := Real.sin_sq_add_cos_sq (2*t)
    rw [Real.sin_two_mul] at hs
    field_simp
    linarith only [hs]
  have hcos : (∫ t in (0:ℝ)..Real.pi, Real.cos (t*4)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_right Real.cos (show (4:ℝ) ≠ 0 by norm_num), integral_cos]
    have h4 : Real.sin (Real.pi * 4) = 0 := by
      rw [mul_comm]
      exact Real.sin_nat_mul_pi 4
    simp [h4]
  have hci : IntervalIntegrable (fun t : ℝ => Real.cos (t*4)) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 Real.pi
  have hc : (∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ) ^ 2 *
      ((2 / Real.pi) * (Real.sin θ) ^ 2)) = 1 := by
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hci,
      hcos, sub_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    field_simp
  norm_num [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
