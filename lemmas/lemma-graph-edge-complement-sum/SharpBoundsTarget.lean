import Mathlib.Combinatorics.SimpleGraph.Finite


namespace CrowdSharp.Lemmas

/-- Graph and Complement Edge Sum |E(G)| + |E(Gᶜ)| = C(n, 2). -/
noncomputable def lemma_graph_edge_complement_sum_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeFinset.card + Gᶜ.edgeFinset.card = Nat.choose n 2

theorem target_lemma : lemma_graph_edge_complement_sum_spec := by
  intro n G hG
  classical
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    rw [← SimpleGraph.edgeFinset_sup]
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rw [sup_compl_eq_top]
  rw [← Finset.card_union_of_disjoint hd,hu,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
