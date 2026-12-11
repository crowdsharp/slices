/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_gnomon_square_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_gnomon_square_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-gnomon-square-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-gnomon-square-step/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Gnomon Step Identity (n² + (2n + 1) = (n + 1)²) (`lemma-w6-gnomon-square-step`):
    Certifies the single gnomon addition advancing n² to (n + 1)². -/
def lemma_w6_gnomon_square_step_spec : Prop :=
  ∀ n : ℕ, n ^ 2 + (2 * n + 1) = (n + 1) ^ 2

theorem target_lemma : lemma_w6_gnomon_square_step_spec := by
  intro n
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
