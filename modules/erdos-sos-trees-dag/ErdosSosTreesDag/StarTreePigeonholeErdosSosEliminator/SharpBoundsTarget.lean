import ErdosSosTreesDag.Specs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin

open scoped Classical

namespace ErdosSosTreesDag.StarTreePigeonholeErdosSosEliminator


theorem star_pigeonhole_es_ok : ErdosSosTreesDag.Specs.StarTreePigeonholeErdosSosEliminatorSpec := by
  classical
  intro n k G T hk _ he ⟨hub, hHub⟩ hEdge
  have hVertex : ∃ w : Fin n, k - 1 ≤ G.degree w := by
    by_contra h
    have hdeg (w : Fin n) : G.degree w ≤ k - 2 := by
      by_contra hw
      exact h ⟨w, by omega⟩
    have hs : (∑ w : Fin n, G.degree w) ≤ ∑ _w : Fin n, (k - 2) :=
      Finset.sum_le_sum (fun w _ => hdeg w)
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    simp at hs
    rw [Nat.mul_comm n (k - 2)] at hs
    omega
  obtain ⟨w, hw⟩ := hVertex
  have hLeaves : Fintype.card {u : Fin k // u ≠ hub} = k - 1 := by
    rw [Fintype.card_subtype_compl (fun u : Fin k => u = hub), Fintype.card_subtype_eq, Fintype.card_fin]
  let neighborEquiv : {u : Fin k // u ≠ hub} ≃ T.neighborSet hub :=
    { toFun := fun u => ⟨u, hHub u u.property⟩
      invFun := fun u => ⟨u, fun hu => T.irrefl (hu ▸ u.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hHubDeg : T.degree hub = k - 1 := by
    rw [← T.card_neighborSet_eq_degree, ← Fintype.card_congr neighborEquiv, hLeaves]
  have hAll : T.incidenceFinset hub = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le (T.incidenceFinset_subset hub)
    rw [T.card_incidenceFinset_eq_degree, hHubDeg]
    omega
  have hHubEdge (u v : Fin k) (huv : T.Adj u v) : u = hub ∨ v = hub := by
    have hmem : s(u, v) ∈ T.incidenceFinset hub := by
      rw [hAll, SimpleGraph.mem_edgeFinset]
      exact huv
    have h := (T.mem_incidenceFinset.mp hmem).2
    simpa [eq_comm] using h
  obtain ⟨emb⟩ : Nonempty ({u : Fin k // u ≠ hub} ↪ G.neighborSet w) :=
    Function.Embedding.nonempty_of_card_le (by rw [hLeaves, G.card_neighborSet_eq_degree]; exact hw)
  let f (u : Fin k) : Fin n := if hu : u = hub then w else emb ⟨u, hu⟩
  have hAdj (u : Fin k) (hu : u ≠ hub) : G.Adj w (f u) := by
    simpa only [f, dite_eq_right hu] using (show G.Adj w (emb ⟨u, hu⟩) from (emb ⟨u, hu⟩).property)
  have hfHub : f hub = w := by simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u = hub
    · subst u
      by_contra hv
      exact G.irrefl (v := w) (by simpa [← huv, hfHub] using hAdj v (Ne.symm hv))
    by_cases hv : v = hub
    · subst v
      exact (G.irrefl (v := w) (by simpa [huv, hfHub] using hAdj u hu)).elim
    · have hsub : emb ⟨u, hu⟩ = emb ⟨v, hv⟩ :=
        Subtype.ext (by simpa only [f, dite_eq_right hu, dite_eq_right hv] using huv)
      exact congrArg Subtype.val (emb.injective hsub)
  · intro u v huv
    rcases hHubEdge u v huv with rfl | rfl
    · rw [hfHub]
      exact hAdj v (fun heq => T.irrefl (heq ▸ huv))
    · rw [hfHub]
      exact (hAdj u (fun heq => T.irrefl (heq ▸ huv))).symm

end ErdosSosTreesDag.StarTreePigeonholeErdosSosEliminator
