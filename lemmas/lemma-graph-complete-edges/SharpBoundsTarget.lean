import Mathlib.Combinatorics.SimpleGraph.Finite


namespace CrowdSharp.Lemmas

/-- Complete Graph Edge Count |E(K_n)| = C(n, 2). -/
noncomputable def lemma_graph_complete_edges_spec : Prop :=
  ∀ n : ℕ, ((⊤ : SimpleGraph (Fin n)).edgeFinset.card) = Nat.choose n 2

theorem target_lemma : lemma_graph_complete_edges_spec := by
  intro n
  simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
