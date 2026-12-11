/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_hockey_pascal_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_hockey_pascal_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-hockey-pascal-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-hockey-pascal-step/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Pascal Recurrence Telescoping Step (C(k + 1, r + 1) − C(k, r + 1) = C(k, r)) (`lemma-w8-hockey-pascal-step`):
    Certifies the telescoping recurrence powering the hockey-stick identity. -/
def lemma_w8_hockey_pascal_step_spec : Prop :=
  ∀ (k r : ℕ), Nat.choose k r + Nat.choose k (r + 1) = Nat.choose (k + 1) (r + 1)

theorem target_lemma : lemma_w8_hockey_pascal_step_spec := by
  intro k r
  exact (Nat.choose_succ_succ' k r).symm

#print axioms target_lemma

end CrowdSharp.Lemmas
