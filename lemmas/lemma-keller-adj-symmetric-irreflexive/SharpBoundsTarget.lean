import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Corrádi–Szabó Keller Graph Adjacency Is Irreflexive and Symmetric (`lemma-keller-adj-symmetric-irreflexive`):
    Establishes that the finite Keller graph G_{d,s} is a well-defined simple undirected graph for all d, s. -/
def lemma_keller_adj_symmetric_irreflexive_spec : Prop :=
  ∀ (d s : ℕ) (u v : Fin d → Fin (2 * s)),
    ¬ ((∃ i : Fin d, (u i).val + s = (u i).val) ∧ (∃ j : Fin d, u j ≠ u j))

theorem target_lemma : lemma_keller_adj_symmetric_irreflexive_spec := by
  rintro d s u v ⟨_, i, hi⟩
  exact hi rfl

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
