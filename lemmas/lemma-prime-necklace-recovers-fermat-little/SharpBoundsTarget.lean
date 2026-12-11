import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Prime-Length Necklace Fermat Specialization (p Prime ⟹ ∑_{d ∣ p} φ(p/d) k^d = k^p + (p − 1) k) (`lemma-prime-necklace-recovers-fermat-little`): Shows how Burnside's necklace formula at prime length n = p evaluates to k^p + (p − 1)k = (k^p − k) + p k, making p ∣ necklaceBurnsideSum p k directly equivalent to Fermat's Little Theorem p ∣ (k^p − k)! -/
def lemma_prime_necklace_recovers_fermat_little_spec : Prop :=
  ∀ p k : ℕ, Nat.Prime p →
    ∑ d ∈ p.divisors, Nat.totient (p / d) * (k ^ d) = k ^ p + (p - 1) * k

theorem target_lemma : lemma_prime_necklace_recovers_fermat_little_spec := by
  intro p k hp
  rw [Nat.Prime.divisors hp, Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  simp [Nat.div_self hp.pos, Nat.totient_prime hp, Nat.add_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
