/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_weierstrass_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_weierstrass_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-weierstrass-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-weierstrass-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Weierstrass Inductive Step (1 + S)(1 + a) ≥ 1 + S + a for S, a ≥ 0 (`lemma-w7-weierstrass-step`):
    Certifies the nonnegative cross-term Sa ≥ 0 dropped at each inductive step. -/
def lemma_w7_weierstrass_step_spec : Prop :=
  ∀ (S a : ℝ), 0 ≤ S → 0 ≤ a → 1 + S + a ≤ (1 + S) * (1 + a)



theorem target_lemma : lemma_w7_weierstrass_step_spec  := by
  intro S a hS ha
  nlinarith only [mul_nonneg hS ha]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
