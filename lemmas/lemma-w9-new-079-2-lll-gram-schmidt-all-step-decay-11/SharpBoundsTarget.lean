/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_079_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_079_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-079-2-lll-gram-schmidt-all-step-decay-11`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-079-2-lll-gram-schmidt-all-step-decay-11/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-079-2-lll-gram-schmidt-all-step-decay-11`) feeding `summit-w9-lll-gram-schmidt-all-step-decay-11-13` (Lovász LLL All-Dimension Gram–Schmidt Squared-Norm Decay Theorem at Reduction Parameter δ = 11/13):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 20, Multiplier m = 5) -/
def w9_new_079_2_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((20 : ℝ) * d i + (5 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((20 : ℝ) * d i + (5 : ℝ)) ^ 2)

theorem target_lemma : w9_new_079_2_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => 20 * d i + 5)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
