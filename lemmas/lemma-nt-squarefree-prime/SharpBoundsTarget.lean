/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_nt_squarefree_prime/ -/

import Mathlib.Data.Nat.Squarefree

namespace CrowdSharp.Lemmas

/-- Every Prime Number is Squarefree. -/
noncomputable def lemma_nt_squarefree_prime_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → Squarefree p

theorem target_lemma : lemma_nt_squarefree_prime_spec := by
  intro p hp
  exact hp.prime.squarefree

#print axioms target_lemma

end CrowdSharp.Lemmas
