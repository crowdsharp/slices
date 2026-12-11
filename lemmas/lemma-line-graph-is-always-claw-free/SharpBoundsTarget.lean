import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Line Graph Claw-Freeness Lemma (Every Line Graph L(H) Is Induced-K_{1,3}-Free) (`lemma-line-graph-is-always-claw-free`): Proves Beineke's foundational lemma: in the line graph of any simple graph, three distinct edges meeting a common 2-vertex center edge e₀ = {a, b} must by pigeonhole include at least two edges sharing a or sharing b. -/
def lemma_line_graph_is_always_claw_free_spec : Prop :=
  ∀ {V : Type} [DecidableEq V] (e0 e1 e2 e3 : Finset V),
    e0.card = 2 →
    (e0 ∩ e1).Nonempty → (e0 ∩ e2).Nonempty → (e0 ∩ e3).Nonempty →
    (e1 ∩ e2).Nonempty ∨ (e2 ∩ e3).Nonempty ∨ (e1 ∩ e3).Nonempty

theorem target_lemma : lemma_line_graph_is_always_claw_free_spec := by
  intro V _ e0 e1 e2 e3 hc h1 h2 h3
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc'⟩ := h3
  rw [Finset.mem_inter] at ha hb hc'
  by_cases hab : a = b
  · exact Or.inl ⟨a, Finset.mem_inter.mpr ⟨ha.2, hab.symm ▸ hb.2⟩⟩
  by_cases hbc : b = c
  · exact Or.inr (Or.inl ⟨b, Finset.mem_inter.mpr ⟨hb.2, hbc.symm ▸ hc'.2⟩⟩)
  by_cases hac : a = c
  · exact Or.inr (Or.inr ⟨a, Finset.mem_inter.mpr ⟨ha.2, hac.symm ▸ hc'.2⟩⟩)
  exfalso
  have hsub : ({a,b,c} : Finset V) ⊆ e0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha.1
    · exact hb.1
    · exact hc'.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩, hc] at hle
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
