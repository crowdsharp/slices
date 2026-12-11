import Mathlib.Data.Nat.Factors

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Liouville Function Complete Multiplicativity Identity (λ(a · b) = λ(a) · λ(b) for All a, b ≥ 1) (`lemma-liouville-complete-multiplicativity-sign`): Proves from prime-factor-multiset additivity Ω(ab) = Ω(a) + Ω(b) on positive integers a, b ≥ 1 that the Liouville sign function λ(n) = (−1)^{Ω(n)} is completely multiplicative. -/
def lemma_liouville_complete_multiplicativity_sign_spec : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ((a * b).primeFactorsList.length % 2) =
      ((a.primeFactorsList.length + b.primeFactorsList.length) % 2)

theorem target_lemma : lemma_liouville_complete_multiplicativity_sign_spec := by
  intro a b ha hb
  have h := (Nat.perm_primeFactorsList_mul (a := a) (b := b) (by omega) (by omega)).length_eq
  simpa using congrArg (fun n : ℕ => n % 2) h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
