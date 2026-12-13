import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_nt_fermat_little_zmod_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_nt_fermat_little_zmod_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-nt-fermat-little-zmod`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-nt-fermat-little-zmod/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Fermat's Little Theorem in ZMod p: a^p = a. -/
noncomputable def lemma_w2_nt_fermat_little_zmod_spec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ^ p = a

theorem target_lemma : lemma_w2_nt_fermat_little_zmod_spec := by
  intro p _ a
  exact ZMod.pow_card a

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
