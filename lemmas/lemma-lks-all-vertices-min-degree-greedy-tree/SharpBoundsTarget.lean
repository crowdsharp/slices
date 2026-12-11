import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical Minimum-Degree Greedy Tree Embedding (δ(G) ≥ k − 1 ⇒ Every k-Vertex Tree T_k ⊆ G) (`lemma-lks-all-vertices-min-degree-greedy-tree`): Every tree on k ≥ 2 vertices has a leaf; deleting the leaf, embedding the (k − 1)-tree by induction, and choosing an unused neighbor among deg ≥ k − 1 > k − 2 embedded vertices embeds T. -/
def lemma_lks_all_vertices_min_degree_greedy_tree_spec : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin k)),
    1 ≤ n → 2 ≤ k →
    T.Connected → T.edgeFinset.card + 1 = k →
    (∀ v : Fin n, k - 1 ≤ G.degree v) →
    ∃ f : Fin k → Fin n,
      Function.Injective f ∧ ∀ u v : Fin k, T.Adj u v → G.Adj (f u) (f v)

private theorem embedTree {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W)
    (m : ℕ) : ∀ {V : Type} [Fintype V] (T : SimpleGraph V), Fintype.card V = m →
    T.IsTree → (∀ w, m - 1 ≤ G.degree w) →
    ∃ f : V → W, Function.Injective f ∧ ∀ u v, T.Adj u v → G.Adj (f u) (f v) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V inst T hm tree deg
    cases subsingleton_or_nontrivial V with
    | inl h =>
      letI := h
      refine ⟨fun _ => Classical.ofNonempty, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
      intro u v e
      exact (e.ne (Subsingleton.elim _ _)).elim
    | inr h =>
      letI := h
      obtain ⟨v,hv⟩ := tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,hp,huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      let S : Set V := {v}ᶜ
      let P : S := ⟨p,hp.ne.symm⟩
      have hcard : Fintype.card S = m-1 := by
        change Fintype.card {x : V // ¬ x = v} = m-1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,hm]
      have hm2 : 1 < m := hm ▸ Fintype.one_lt_card
      have htree : (T.induce S).IsTree :=
        ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hv,tree.isAcyclic.induce S⟩
      obtain ⟨f,fi,fa⟩ := ih (m-1) (by omega) (T.induce S) hcard htree
        (fun w => by have := deg w; omega)
      let used := Finset.univ.image f
      have hfu (u : S) : f u ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have count : used.card = m-1 := by
        rw [Finset.card_image_of_injective _ fi, Finset.card_univ, hcard]
      have cardlt : (used.erase (f P)).card < (G.neighborFinset (f P)).card := by
        rw [Finset.card_erase_of_mem (hfu P),count,G.card_neighborFinset_eq_degree]
        have := deg (f P)
        omega
      obtain ⟨w,hw,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card cardlt
      have adj : G.Adj (f P) w := (G.mem_neighborFinset _ _).mp hw
      have fresh (u : S) : w ≠ f u := by
        rintro rfl
        exact hout (Finset.mem_erase.mpr ⟨adj.ne.symm,hfu u⟩)
      let F (x : V) := if hx : x = v then w else f ⟨x,hx⟩
      have atv : F v = w := by simp [F]
      have off (x : V) (hx : x ≠ v) : F x = f ⟨x,hx⟩ := by simp [F,hx]
      have atp : F p = f P := off p hp.ne.symm
      refine ⟨F, ?_, ?_⟩
      · intro x y he
        by_cases hx : x=v
        · subst x
          by_contra hy
          exact fresh ⟨y,Ne.symm hy⟩ (atv.symm.trans (he.trans (off _ (Ne.symm hy))))
        · by_cases hy : y=v
          · subst y
            exact (fresh ⟨x,hx⟩ ((off _ hx).symm.trans (he.trans atv)).symm).elim
          · exact congrArg Subtype.val (fi ((off _ hx).symm.trans (he.trans (off _ hy))))
      · intro x y e
        by_cases hx : x=v
        · subst x
          have := huniq y e
          subst y
          simpa only [atv,atp] using adj.symm
        · by_cases hy : y=v
          · subst y
            have := huniq x e.symm
            subst x
            simpa only [atv,atp] using adj
          · rw [off _ hx,off _ hy]
            exact fa ⟨x,hx⟩ ⟨y,hy⟩ e

theorem target_lemma : lemma_lks_all_vertices_min_degree_greedy_tree_spec := by
  classical
  intro n k G T hn hk conn edges deg
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have tree : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn,by
    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,Fintype.card_fin] using edges⟩
  exact embedTree G k T (Fintype.card_fin k) tree deg

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
