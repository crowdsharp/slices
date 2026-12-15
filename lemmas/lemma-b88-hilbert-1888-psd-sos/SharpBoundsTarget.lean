/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b88_hilbert_1888_psd_sos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b88_hilbert_1888_psd_sos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b88-hilbert-1888-psd-sos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b88-hilbert-1888-psd-sos/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem crowdsharp_motzkin_decomposition (x y : ℝ) :
    x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 =
      (x*y)^2 * (x^2 + y^2 - 2*|x*y|) + (|x*y|-1)^2 * (2*|x*y|+1) := by
  by_cases h : 0 ≤ x*y
  · rw [abs_of_nonneg h]
    ring
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

theorem crowdsharp_motzkin_first_factor_nonneg (x y : ℝ) :
    0 ≤ x^2 + y^2 - 2*|x*y| := by
  by_cases h : 0 ≤ x*y
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (x-y)]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith [sq_nonneg (x+y)]

namespace CrowdSharp.Lemmas

/-- Hilbert's 1888 Exact PSD = SOS Classification: Explains the gap between nonnegative polynomials and Sum-of-Squares certificates. -/
noncomputable def lemma_b88_hilbert_1888_psd_sos_spec : Prop :=
  ∀ (x y : ℝ), 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1

theorem target_lemma : lemma_b88_hilbert_1888_psd_sos_spec := by
  intro x y
  rw [crowdsharp_motzkin_decomposition]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (crowdsharp_motzkin_first_factor_nonneg x y))
    (mul_nonneg (sq_nonneg _) (by linarith [abs_nonneg (x*y)]))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
