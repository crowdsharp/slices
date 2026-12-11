/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b74_peano_kernel/ -/

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Peano Kernel Representation for Quadrature Error: Unifies midpoint, trapezoid, Simpson, and Gauss–Legendre error constants. -/
noncomputable def lemma_b74_peano_kernel_spec : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ 1) → |((f 0 + f 1) / 2) - ∫ t in (0 : ℝ)..1, f t| ≤ (1 : ℝ) / 12

theorem target_lemma : lemma_b74_peano_kernel_spec := by
  intro f hf hb
  let w : ℝ → ℝ := fun t => t * (1 - t) / 2
  let wp : ℝ → ℝ := fun t => 1 / 2 - t
  have hwD (t : ℝ) : HasDerivAt w (wp t) t := by
    convert ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).div_const 2 using 1 <;>
      simp [w, wp, Pi.sub_apply]
    ring
  have hwpD (t : ℝ) : HasDerivAt wp (-1) t := by
    convert (hasDerivAt_const t ((1 : ℝ) / 2)).sub (hasDerivAt_id t) using 1
    · funext u
      rfl
    · ring
  have hcontW : Continuous w := by dsimp [w]; fun_prop
  have hcontWp : Continuous wp := by dsimp [wp]; fun_prop
  have hcontF := hf.continuous
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hcontF' := hf'.continuous
  have hcontF'' := hf'.continuous_deriv (by norm_num)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf' : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
  have hi₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun t _ => hwD t) (fun t _ => (hdf' t).hasDerivAt)
    (hcontWp.intervalIntegrable _ _) (hcontF''.intervalIntegrable _ _)
  have hi₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun t _ => hwpD t) (fun t _ => (hdf t).hasDerivAt)
    (continuous_const.intervalIntegrable _ _) (hcontF'.intervalIntegrable _ _)
  have hi : (∫ t in (0 : ℝ)..1, w t * deriv (deriv f) t) =
      (f 0 + f 1) / 2 - (∫ t in (0 : ℝ)..1, f t) := by
    rw [hi₁, hi₂]
    simp [w, wp, intervalIntegral.integral_neg]
    ring
  have hwInt : (∫ t in (0 : ℝ)..1, w t) = 1 / 12 := by
    have hfun : w = fun t => (1 / 2 : ℝ) * t ^ 1 - (1 / 2 : ℝ) * t ^ 2 := by
      funext t
      dsimp [w]
      ring
    rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    · norm_num
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← hi, ← hwInt]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hcontW.mul hcontF'').abs.intervalIntegrable _ _) (hcontW.intervalIntegrable _ _)
  intro t ht
  have hw₀ : 0 ≤ w t := div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by norm_num)
  change |w t * deriv (deriv f) t| ≤ w t
  rw [abs_mul, abs_of_nonneg hw₀]
  exact mul_le_of_le_one_right hw₀ (hb t ht)

#print axioms target_lemma

end CrowdSharp.Lemmas
