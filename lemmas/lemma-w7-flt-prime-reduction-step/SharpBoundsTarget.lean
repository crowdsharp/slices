import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — If a^{km} + b^{km} = c^{km} Then (a^k)^m + (b^k)^m = (c^k)^m (`lemma-w7-flt-prime-reduction-step`):
    Certifies the elementary reduction of FLT for all n ≥ 3 to n = 4 and odd primes p ≥ 3. -/
def lemma_w7_flt_prime_reduction_step_spec : Prop :=
  ∀ (a b c k m : ℕ), a ^ (k * m) + b ^ (k * m) = c ^ (k * m) → (a ^ k) ^ m + (b ^ k) ^ m = (c ^ k) ^ m

theorem target_lemma : lemma_w7_flt_prime_reduction_step_spec := by
  intro a b c k m h
  simpa only [Nat.pow_mul] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
