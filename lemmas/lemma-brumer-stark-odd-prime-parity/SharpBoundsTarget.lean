import Mathlib.Data.Nat.Prime.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Prime p ≥ 3 Is Odd (p % 2 = 1) (`lemma-brumer-stark-odd-prime-parity`):
    Certifies that the Dasgupta–Kakde odd-prime domain p ≥ 3 coincides with all primes p ≠ 2. -/
def lemma_brumer_stark_odd_prime_parity_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p % 2 = 1

theorem target_lemma : lemma_brumer_stark_odd_prime_parity_spec := by
  intro p hp h
  exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
