/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_omega_prime_eq_one/ -/

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

namespace CrowdSharp.Lemmas

/-- Distinct Prime Factor Count on Primes ω(p) = 1. -/
noncomputable def lemma_w8_omega_prime_eq_one_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → p.primeFactors.card = 1

theorem target_lemma : lemma_w8_omega_prime_eq_one_spec := by
  intro p hp
  rw [hp.primeFactors, Finset.card_singleton]

#print axioms target_lemma

end CrowdSharp.Lemmas
