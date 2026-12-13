import Mathlib.Algebra.IsPrimePow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_nt_prime_is_primepow_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_nt_prime_is_primepow_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-nt-prime-is-primepow`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-nt-prime-is-primepow/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Every Prime Number is a Prime Power. -/
noncomputable def lemma_w4_nt_prime_is_primepow_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → IsPrimePow p

theorem target_lemma : lemma_w4_nt_prime_is_primepow_spec := by
  intro p hp
  exact hp.isPrimePow

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
