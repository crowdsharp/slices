/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_hockey_r0_count_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_hockey_r0_count_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-hockey-r0-count`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-hockey-r0-count/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Hockey-Stick r = 0 Case (∑_{i=0}^n 1 = n + 1 = C(n + 1, 1)) (`lemma-w8-hockey-r0-count`):
    Certifies the r = 0 column sum of Pascal's triangle. -/
def lemma_w8_hockey_r0_count_spec : Prop :=
  ∀ (n : ℕ), Nat.choose (n + 1) 1 = n + 1

theorem target_lemma : lemma_w8_hockey_r0_count_spec := by
  intro n
  exact Nat.choose_one_right (n + 1)

#print axioms target_lemma

end CrowdSharp.Lemmas
