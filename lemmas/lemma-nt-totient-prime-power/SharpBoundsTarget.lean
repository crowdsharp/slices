/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_nt_totient_prime_power/ -/

import Mathlib.Data.Nat.Totient

namespace CrowdSharp.Lemmas

/-- Euler Totient of Prime Power φ(p^k) = p^{k-1}(p-1). -/
noncomputable def lemma_nt_totient_prime_power_spec : Prop :=
  ∀ p k : ℕ, Nat.Prime p → 1 ≤ k → Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1)

theorem target_lemma : lemma_nt_totient_prime_power_spec := by
  intro p k hp hk
  exact Nat.totient_prime_pow hp hk

#print axioms target_lemma

end CrowdSharp.Lemmas
