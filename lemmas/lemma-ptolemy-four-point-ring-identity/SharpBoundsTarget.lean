/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ptolemy_four_point_ring_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ptolemy_four_point_ring_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ptolemy-four-point-ring-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ptolemy-four-point-ring-identity/ (exclude .lake/) -/

import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Euler–Ptolemy Four-Point Ring Identity ((z₁ − z₃)(z₂ − z₄) = (z₁ − z₂)(z₃ − z₄) + (z₂ − z₃)(z₁ − z₄)) (`lemma-ptolemy-four-point-ring-identity`): Proves the universal 4-point difference identity underlying both Ptolemy's inequality and cross-ratio invariance p + q = 1. -/
def lemma_ptolemy_four_point_ring_identity_spec : Prop :=
  ∀ {R : Type} [CommRing R] (z1 z2 z3 z4 : R),
    (z1 - z3) * (z2 - z4) = (z1 - z2) * (z3 - z4) + (z2 - z3) * (z1 - z4)

theorem target_lemma : lemma_ptolemy_four_point_ring_identity_spec := by
  intro R _ a b c d
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
