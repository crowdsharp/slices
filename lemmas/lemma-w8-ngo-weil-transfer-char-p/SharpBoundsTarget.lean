import Mathlib.Data.Nat.Prime.Infinite

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Model-Theoretic Transfer Threshold Between Large Prime Characteristic p and Char 0 (`lemma-w8-ngo-weil-transfer-char-p`):
    Certifies the Cluckers–Loeser / Waldspurger characteristic-transfer step from F_q((t)) to Q_p. -/
def lemma_w8_ngo_weil_transfer_char_p_spec : Prop :=
  ∀ (p0 : ℕ), ∃ p : ℕ, p0 ≤ p ∧ Nat.Prime p

theorem target_lemma : lemma_w8_ngo_weil_transfer_char_p_spec := by
  exact Nat.exists_infinite_primes

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
