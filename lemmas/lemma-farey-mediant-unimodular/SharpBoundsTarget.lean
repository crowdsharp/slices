/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_farey_mediant_unimodular_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_farey_mediant_unimodular_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-farey-mediant-unimodular`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-farey-mediant-unimodular/ (exclude .lake/) -/

import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Farey Mediant Unimodularity: bc - ad = 1 ⇒ (a+c, b+d) Is Unimodular with Both Neighbors -/
noncomputable def lemma_farey_mediant_unimodular_spec : Prop :=
  ∀ a b c d : ℤ, b * c - a * d = 1 →
    b * (a + c) - a * (b + d) = 1 ∧ (b + d) * c - (a + c) * d = 1

theorem target_lemma : lemma_farey_mediant_unimodular_spec := by
  intro a b c d h
  constructor <;> linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
