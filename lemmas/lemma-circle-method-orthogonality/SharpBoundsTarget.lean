/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-circle-method-orthogonality/ -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace CrowdSharp.Lemmas

open MeasureTheory

/-- Exact Fourier orthogonality on [0, 1] for integer m. -/
def circle_orthogonality_spec : Prop :=
  ∀ m : ℤ,
    (∫ α in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (m : ℂ))) =
      if m = 0 then (1 : ℂ) else 0

theorem target_lemma : circle_orthogonality_spec := by
  intro m
  by_cases hm : m = 0
  · subst m
    simp
  · rw [if_neg hm]
    let c : ℂ := m * (2 * Real.pi * Complex.I)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm) (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have h (t : ℝ) : 2 * (Real.pi : ℂ) * Complex.I * t * m = c * t := by dsimp [c]; ring
    simp_rw [h]
    rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      integral_exp_mul_complex hc]
    simp [c, Complex.exp_int_mul_two_pi_mul_I]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
