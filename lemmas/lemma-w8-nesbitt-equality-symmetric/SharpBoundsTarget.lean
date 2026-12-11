/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_nesbitt_equality_symmetric_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_nesbitt_equality_symmetric_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-nesbitt-equality-symmetric`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-nesbitt-equality-symmetric/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Nesbitt Equality Achieved at a = b = c = 1 (1/2 + 1/2 + 1/2 = 3/2) (`lemma-w8-nesbitt-equality-symmetric`):
    Certifies tightness of the constant 3/2 at the symmetric point a = b = c. -/
def lemma_w8_nesbitt_equality_symmetric_spec : Prop :=
  (1 : ℝ) / (1 + 1) + 1 / (1 + 1) + 1 / (1 + 1) = 3 / 2



theorem target_lemma : lemma_w8_nesbitt_equality_symmetric_spec  := by
  norm_num [lemma_w8_nesbitt_equality_symmetric_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
