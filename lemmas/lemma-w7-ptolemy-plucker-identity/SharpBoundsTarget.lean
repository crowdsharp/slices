/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_ptolemy_plucker_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_ptolemy_plucker_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-ptolemy-plucker-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-ptolemy-plucker-identity/ (exclude .lake/) -/

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Norm

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Complex Plücker 4-Point Identity (z₁ − z₃)(z₂ − z₄) = (z₁ − z₂)(z₃ − z₄) + (z₂ − z₃)(z₁ − z₄) (`lemma-w7-ptolemy-plucker-identity`):
    Certifies the exact complex polynomial identity powering Ptolemy's inequality in one line. -/
def lemma_w7_ptolemy_plucker_identity_spec : Prop :=
  ∀ (z1 z2 z3 z4 : ℂ), (z1 - z3) * (z2 - z4) = (z1 - z2) * (z3 - z4) + (z2 - z3) * (z1 - z4)

private theorem plucker_four (z1 z2 z3 z4 : ℂ) :
    (z1-z3)*(z2-z4) = (z1-z2)*(z3-z4) + (z2-z3)*(z1-z4) := by ring

theorem target_lemma : lemma_w7_ptolemy_plucker_identity_spec  := by
  exact plucker_four

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
