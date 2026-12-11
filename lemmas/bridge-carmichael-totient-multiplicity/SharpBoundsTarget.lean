import Mathlib.Data.Nat.Totient

namespace CrowdSharp.Lemmas

/-- Base step of Carmichael's totient bridge: any odd n satisfies φ(2n) = φ(n), so a unique-totient n must be even. -/
def bridge_carmichael_even_spec : Prop :=
  ∀ n : ℕ, Odd n → Nat.totient (2 * n) = Nat.totient n

theorem target_lemma : bridge_carmichael_even_spec := by
  exact fun _ h => Nat.totient_two_mul_of_odd h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
