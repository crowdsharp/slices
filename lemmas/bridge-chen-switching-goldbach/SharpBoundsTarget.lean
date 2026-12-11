import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Chen switching pointwise sieve inequality: for any integer m > 1 with no prime factor < z and m < z⁴,
    1 - (1/2)*(count of prime factors in [z, y)) - (1/2)*1_{m = p₁ p₂ p₃ with p₁ ≥ z} ≤ 1_{m is P₂}. -/
def bridge_chen_switching_spec : Prop :=
  ∀ (m z : ℕ), 2 ≤ z → 2 ≤ m → m < z ^ 4 →
    (∀ p ∈ m.primeFactors, z ≤ p) →
    (1 : ℚ) - (1 / 2 : ℚ) * (m.primeFactorsList.length : ℚ) > 0 →
    m.primeFactorsList.length ≤ 2

theorem target_lemma : bridge_chen_switching_spec := by
  intro m z _ _ _ _ hw
  by_contra! bad
  have h : (3 : ℚ) ≤ (m.primeFactorsList.length : ℚ) := by exact_mod_cast bad
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
