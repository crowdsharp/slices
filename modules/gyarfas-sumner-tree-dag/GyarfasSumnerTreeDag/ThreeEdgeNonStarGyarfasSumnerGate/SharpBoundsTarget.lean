import GyarfasSumnerTreeDag.Specs

open scoped Classical

namespace GyarfasSumnerTreeDag.ThreeEdgeNonStarGyarfasSumnerGate

private theorem clique_one_with_symmetry (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hdiag : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hnot : ¬ ∃ S : Finset (Fin n), S.card = 2 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = true) :
    ∃ col : Fin n → Fin 1, ∀ u v, adj u v = true → col u ≠ col v := by
  refine ⟨fun _ => 0, ?_⟩
  intro u v h
  have hne : u ≠ v := by
    rintro rfl
    simp [hdiag] at h
  exfalso
  apply hnot
  refine ⟨{u,v}, Finset.card_pair hne, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact h
  · exact (hsym _ _).trans h
  · exact (hxy rfl).elim


theorem non_star_gs_gate_ok : GyarfasSumnerTreeDag.Specs.ThreeEdgeNonStarGyarfasSumnerGateSpec := by
  intro _ hsmall _ htail m ω adjT hω hdiag hsym hcount hpaths
  by_cases hw : ω = 1
  · subst ω
    refine ⟨1, ?_⟩
    intro n adj hdiagG hsymG hK _
    exact clique_one_with_symmetry n adj hdiagG hsymG hK
  by_cases hm : m ≤ 2
  · exact ⟨ω, hsmall m ω adjT hm hω hdiag hsym hcount hpaths⟩
  · exact htail m ω adjT (by omega) (by omega) hdiag hsym hcount hpaths

end GyarfasSumnerTreeDag.ThreeEdgeNonStarGyarfasSumnerGate
