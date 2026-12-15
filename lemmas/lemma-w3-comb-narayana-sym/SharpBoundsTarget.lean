import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Narayana Symmetry N(n, k) = N(n, n + 1 - k). -/
noncomputable def lemma_w3_comb_narayana_sym_spec : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → Nat.choose n k * Nat.choose n (k - 1) = Nat.choose n (n + 1 - k) * Nat.choose n (n - k)

theorem target_lemma : lemma_w3_comb_narayana_sym_spec := by
  intro n k h1 hkn
  have hk : k - 1 ≤ n := by omega
  have hs : n + 1 - k = n - (k - 1) := by omega
  rw [hs, Nat.choose_symm hk, Nat.choose_symm hkn, Nat.mul_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
