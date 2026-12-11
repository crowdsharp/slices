import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Dimension d = 1 Keller Graph Has No Edge (Every 1D Unit Tiling Shares Faces) (`lemma-keller-dim1-no-2clique`):
    Proves that in dimension 1 the two distinct coordinate requirements i != j of kellerAdj are vacuously impossible. -/
def lemma_keller_dim1_no_2clique_spec : Prop :=
  ∀ (s : ℕ) (u v : Fin 1 → Fin (2 * s)),
    ¬ ((∃ i : Fin 1, (u i).val + s = (v i).val ∨ (v i).val + s = (u i).val) ∧
       (∃ j : Fin 1, u j ≠ v j ∧ (u j).val + s ≠ (v j).val ∧ (v j).val + s ≠ (u j).val))

theorem target_lemma : lemma_keller_dim1_no_2clique_spec := by
  intro s u v h
  obtain ⟨⟨i, hi⟩, ⟨j, _, h₁, h₂⟩⟩ := h
  have hij : i = j := Subsingleton.elim _ _
  subst j
  exact hi.elim h₁ h₂

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
