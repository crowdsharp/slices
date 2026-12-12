import Mathlib.Data.Nat.Basic


namespace CrowdSharp.Lemmas

/-- Symmetry of Kirchhoff Complete Bipartite Tree Formula τ(K_{m,n}) = τ(K_{n,m}). -/
noncomputable def lemma_graph_bipartite_tree_sym_spec : Prop :=
  ∀ m n : ℕ, m ^ (n - 1) * n ^ (m - 1) = n ^ (m - 1) * m ^ (n - 1)

theorem target_lemma : lemma_graph_bipartite_tree_sym_spec := by
  intro m n
  exact Nat.mul_comm _ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
