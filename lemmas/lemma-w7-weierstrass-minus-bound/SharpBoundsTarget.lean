/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_weierstrass_minus_bound_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_weierstrass_minus_bound_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-weierstrass-minus-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-weierstrass-minus-bound/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Dual Weierstrass Bound for aᵢ ∈ [0, 1] (∏ (1 − aᵢ) ≥ 1 − ∑ aᵢ) (`lemma-w7-weierstrass-minus-bound`):
    Certifies the 2-factor union-bound dual (1 − a)(1 − b) = 1 − a − b + ab ≥ 1 − a − b. -/
def lemma_w7_weierstrass_minus_bound_spec : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → 1 - a - b ≤ (1 - a) * (1 - b)



theorem target_lemma : lemma_w7_weierstrass_minus_bound_spec  := by
  intro a b ha hb
  nlinarith only [mul_nonneg ha hb]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
