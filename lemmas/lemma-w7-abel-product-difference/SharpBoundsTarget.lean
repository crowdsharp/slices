/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_abel_product_difference_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_abel_product_difference_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-abel-product-difference`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-abel-product-difference/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Discrete Product Rule a_{k+1} B_{k+1} − a_k B_k = a_k (B_{k+1} − B_k) + (a_{k+1} − a_k) B_{k+1} (`lemma-w7-abel-product-difference`):
    Certifies the discrete Leibniz rule summed to obtain Abel's summation by parts. -/
def lemma_w7_abel_product_difference_spec : Prop :=
  ∀ (a0 a1 b0 b1 : ℝ), a1 * b1 - a0 * b0 = a0 * (b1 - b0) + (a1 - a0) * b1

theorem target_lemma : lemma_w7_abel_product_difference_spec := by
  intro a0 a1 b0 b1
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
