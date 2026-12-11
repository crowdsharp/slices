import Mathlib.Data.Nat.Choose.Dvd

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Freshman's Dream Prime Divisibility Lemma (p Prime ⟹ p ∣ C(p, k) for All 1 ≤ k < p) (`lemma-frobenius-binomial-prime-characterization`): Proves the forward direction of AKS and Agrawal's Conjecture: for every odd prime p, p divides every interior binomial coefficient C(p, k) (1 ≤ k < p), so (X − 1)^p ≡ X^p − 1 (mod p) holds identically before and after reduction mod X^r − 1. -/
def lemma_frobenius_binomial_prime_characterization_spec : Prop :=
  ∀ (p k : ℕ), Nat.Prime p → 1 ≤ k → k < p → p ∣ Nat.choose p k

theorem target_lemma : lemma_frobenius_binomial_prime_characterization_spec := by
  intro p k hp hk hkp
  exact hp.dvd_choose_self (by omega) hkp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
