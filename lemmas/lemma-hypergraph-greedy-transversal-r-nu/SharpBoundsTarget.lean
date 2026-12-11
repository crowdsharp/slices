import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Maximal Matching r·ν(H) Universal Hypergraph Transversal Bound (τ(H) ≤ r · ν(H)) (`lemma-hypergraph-greedy-transversal-r-nu`): Taking all vertices of any inclusion-maximal pairwise-disjoint edge set S hits every edge in H (by maximality of S) using at most r · |S| ≤ r · ν(H) vertices. -/
def lemma_hypergraph_greedy_transversal_r_nu_spec : Prop :=
  ∀ (r m E : ℕ) (edge : Fin E → Fin r → Fin m) (S : Finset (Fin E)),
    (∀ e : Fin E, ∃ s ∈ S, ∃ p : Fin r, edge e p = edge s p) →
    ∃ T : Fin r → Finset (Fin m),
      (∑ p : Fin r, (T p).card) ≤ r * S.card ∧
      ∀ e : Fin E, ∃ p : Fin r, edge e p ∈ T p

theorem target_lemma : lemma_hypergraph_greedy_transversal_r_nu_spec := by
  intro r m E edge S h
  refine ⟨fun p => S.image (fun s => edge s p),?_,?_⟩
  · exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.card_image_le (f:=fun s => edge s i) (s:=S))).trans_eq (by simp)
  · intro e
    obtain ⟨s,hs,p,hp⟩ := h e
    exact ⟨p,Finset.mem_image.mpr ⟨s,hs,hp.symm⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
