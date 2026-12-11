/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_fermat_freshman_dream_zmod_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_fermat_freshman_dream_zmod_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-fermat-freshman-dream-zmod`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-fermat-freshman-dream-zmod/ (exclude .lake/) -/

import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Freshman's Dream in ZMod p ((a + b)^p = a^p + b^p) (`lemma-w7-fermat-freshman-dream-zmod`):
    Certifies additivity of the Frobenius map x ↦ x^p on ZMod p. -/
def lemma_w7_fermat_freshman_dream_zmod_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p), (a + b) ^ p = a ^ p + b ^ p

theorem target_lemma : lemma_w7_fermat_freshman_dream_zmod_spec := by
  intro p hp a b
  simp only [ZMod.pow_card]

#print axioms target_lemma

end CrowdSharp.Lemmas
