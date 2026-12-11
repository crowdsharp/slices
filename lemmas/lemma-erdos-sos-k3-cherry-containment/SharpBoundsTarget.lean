/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_sos_k3_cherry_containment/ -/

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Sós k = 3 Case (2|E(G)| > n Forces a Degree-≥2 Vertex and 3-Vertex Tree P₃ ⊆ G) (`lemma-erdos-sos-k3-cherry-containment`): By the handshaking lemma ∑ deg(v) = 2|E(G)| > n, some vertex v has degree ≥ 2, embedding the unique 3-vertex tree P₃. -/
def lemma_erdos_sos_k3_cherry_containment_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    n < 2 * G.edgeFinset.card →
    ∃ v u w : Fin n, u ≠ w ∧ G.Adj v u ∧ G.Adj v w

theorem target_lemma : lemma_erdos_sos_k3_cherry_containment_spec := by
  intro n G hn
  have hv : ∃ v, 1 < G.degree v := by
    by_contra! h
    have hs : (∑ v, G.degree v) ≤ ∑ _v : Fin n, (1:ℕ) :=
      Finset.sum_le_sum (fun v _ => h v)
    simp [G.sum_degrees_eq_twice_card_edges] at hs
    omega
  obtain ⟨v,hv⟩ := hv
  have hcard : 1 < (G.neighborFinset v).card := by simpa using hv
  obtain ⟨u,hu,w,hw,hn⟩ := Finset.one_lt_card_iff_nontrivial.1 hcard
  exact ⟨v,u,w,hn,(G.mem_neighborFinset v u).1 hu,(G.mem_neighborFinset v w).1 hw⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
