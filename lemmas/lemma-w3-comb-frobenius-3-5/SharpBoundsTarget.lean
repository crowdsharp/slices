import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_frobenius_3_5_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_frobenius_3_5_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-frobenius-3-5`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-frobenius-3-5/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- McNugget Pair (3, 5): Largest Non-Representable Integer is 7. -/
noncomputable def lemma_w3_comb_frobenius_3_5_spec : Prop :=
  ¬∃ x y : ℕ, 3 * x + 5 * y = 7

theorem target_lemma : lemma_w3_comb_frobenius_3_5_spec := by
  rintro ⟨x,y,h⟩
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
