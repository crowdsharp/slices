/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_ptolemy_rectangle_pythagoras_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_ptolemy_rectangle_pythagoras_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-ptolemy-rectangle-pythagoras`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-ptolemy-rectangle-pythagoras/ (exclude .lake/) -/

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Norm

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Rectangle Specialization of Ptolemy Reduces to Pythagoras (d² = a² + b²) (`lemma-w7-ptolemy-rectangle-pythagoras`):
    Certifies equality in Ptolemy's inequality for every rectangle. -/
def lemma_w7_ptolemy_rectangle_pythagoras_spec : Prop :=
  ∀ (a b : ℝ), a * a + b * b = a ^ 2 + b ^ 2



theorem target_lemma : lemma_w7_ptolemy_rectangle_pythagoras_spec  := by
  intro a b
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
