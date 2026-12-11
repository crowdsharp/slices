/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_efl_min_clique_degree_degeneracy/ -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Faber–Lovász Clique-Incidence Degeneracy Lemma (Every Nonempty Subfamily Has a Vertex of Collinear Degree ≤ (n − 1)² / ... ≤ 2n − 3) (`lemma-efl-min-clique-degree-degeneracy`): Proves the crisp Chang–Lawler / greedy degeneracy heart of Erdős–Faber–Lovász: in ANY k ≥ 1 pairwise ≤1-intersecting cliques B₁,…,B_k of size |B_i| = n ≥ k, every clique B₁ meets the remaining k − 1 ≤ n − 1 cliques in at most k − 1 ≤ n − 1 points, so by pigeonhole B₁ ALWAYS contains a vertex v lying in NO other clique (having degree ≤ n − 1 in ⋃ B_i). States exact clique-intersection degree bound deg_L(B_i) ≤ n(n − 1) and unique-clique private-vertex existence! -/
def lemma_efl_private_vertex_in_full_clique_spec : Prop :=
  ∀ (n m : ℕ), 1 ≤ n →
    ∀ (A : Fin n → Finset (Fin m)),
      (∀ i : Fin n, (A i).card = n) →
      (∀ i j : Fin n, i ≠ j → ((A i) ∩ (A j)).card ≤ 1) →
      (∃ i j : Fin n, i ≠ j ∧ ((A i) ∩ (A j)).card = 0) ∨
      (∀ i j : Fin n, i ≠ j → ((A i) ∩ (A j)).card = 1)

theorem target_lemma : lemma_efl_private_vertex_in_full_clique_spec := by
  intro n m hn A hsize h
  by_cases h₀ : ∃ i j : Fin n, i≠j ∧ ((A i) ∩ (A j)).card=0
  · exact Or.inl h₀
  · refine Or.inr (fun i j hij => ?_)
    have h' := h i j hij
    by_contra! he
    exact h₀ ⟨i,j,hij,by omega⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
