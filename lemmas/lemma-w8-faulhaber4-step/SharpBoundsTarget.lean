/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_faulhaber4_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_faulhaber4_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-faulhaber4-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-faulhaber4-step/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Faulhaber-4 Inductive Polynomial Step in ℤ (`lemma-w8-faulhaber4-step`):
    Certifies the exact quintic polynomial step closing Faulhaber's fourth-power sum. -/
def lemma_w8_faulhaber4_step_spec : Prop :=
  ∀ (n : ℤ),
    n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) + 30 * (n + 1) ^ 4 =
      (n + 1) * (n + 2) * (2 * n + 3) * (3 * (n + 1) ^ 2 + 3 * (n + 1) - 1)

theorem target_lemma : lemma_w8_faulhaber4_step_spec := by
  intro n
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
