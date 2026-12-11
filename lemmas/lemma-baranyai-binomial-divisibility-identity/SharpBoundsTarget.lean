import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Baranyai Binomial Divisibility Identity (C(m k, k) = m · C(m k − 1, k − 1) for All m, k ≥ 1) (`lemma-baranyai-binomial-divisibility-identity`): Proves that k | n (n = m k) guarantees exact divisibility of the total hyperedge count C(mk, k) by the matching size m, with exact 1-factor count C(mk − 1, k − 1). -/
def lemma_baranyai_binomial_divisibility_identity_spec : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
    Nat.choose (m * k) k = m * Nat.choose (m * k - 1) (k - 1)

theorem target_lemma : lemma_baranyai_binomial_divisibility_identity_spec := by
  intro m k _ hk
  exact Nat.choose_mul_right (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
