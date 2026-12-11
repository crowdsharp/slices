/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_078_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_078_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-078-2-lll-gram-schmidt-all-step-decay-10`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-078-2-lll-gram-schmidt-all-step-decay-10/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-078-2-lll-gram-schmidt-all-step-decay-10`) feeding `summit-w9-lll-gram-schmidt-all-step-decay-10-12` (Lovász LLL All-Dimension Gram–Schmidt Squared-Norm Decay Theorem at Reduction Parameter δ = 5/6):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 17, Multiplier m = 5) -/
def w9_new_078_2_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((17 : ℝ) * d i + (5 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((17 : ℝ) * d i + (5 : ℝ)) ^ 2)

theorem target_lemma : w9_new_078_2_spec := by
  intro n d
  have hd := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (17 : ℝ) * d i + 5)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hd

#print axioms target_lemma

end CrowdSharp.Lemmas
