import Mathlib.Data.Nat.Choose.Vandermonde

namespace CrowdSharp.Lemmas

/-- Diagonal Vandermonde Identity ∑_{k=0}^n C(n,k)² = C(2n,n). -/
noncomputable def lemma_comb_vandermonde_diag_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 = Nat.choose (2 * n) n

theorem target_lemma : lemma_comb_vandermonde_diag_spec := by
  intro n
  exact Nat.sum_range_choose_sq n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
