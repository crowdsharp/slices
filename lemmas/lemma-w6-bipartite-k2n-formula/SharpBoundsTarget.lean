import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{2,n} Spanning Trees τ(K_{2,n}) = n · 2^{n-1}. -/
noncomputable def lemma_w6_bipartite_k2n_formula_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) * n ^ (2 - 1) = n * 2 ^ (n - 1)

theorem target_lemma : lemma_w6_bipartite_k2n_formula_spec := by
  intro n hn
  change 2^(n-1)*n^1 = n*2^(n-1)
  rw [Nat.pow_one, Nat.mul_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
