import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ptolemy_inversion_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ptolemy_inversion_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ptolemy-inversion-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ptolemy-inversion-identity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complex Algebraic Ptolemy Identity: (a-c)(b-d) = (a-b)(c-d) + (a-d)(b-c) -/
noncomputable def lemma_ptolemy_inversion_identity_spec : Prop :=
  ∀ a b c d : ℂ, (a - c) * (b - d) = (a - b) * (c - d) + (a - d) * (b - c)

theorem target_lemma : lemma_ptolemy_inversion_identity_spec := by
  intro a b c d
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
