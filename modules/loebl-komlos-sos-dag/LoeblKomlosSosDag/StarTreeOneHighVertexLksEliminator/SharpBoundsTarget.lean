import LoeblKomlosSosDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Star

namespace LoeblKomlosSosDag.StarTreeOneHighVertexLksEliminator

open Specs SimpleGraph

theorem star_one_high_lks_ok : StarTreeOneHighVertexLksEliminatorSpec := by
  classical
  intro n k G T hn hk hconn htree ⟨hub, hhub⟩ hhalf
  have htree' : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card] using htree⟩
  have hstar : T = starGraph hub :=
    eq_starGraph_of_isUniversal_of_cliqueFree_three (fun _ h => hhub _ h.symm)
      htree'.isAcyclic.cliqueFree_three
  have hpos : 0 < (Finset.univ.filter (fun v : Fin n => k - 1 ≤ G.degree v)).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hd := (Finset.mem_filter.mp hv).2
  let S : Set (Fin k) := ({hub} : Set (Fin k))ᶜ
  have hc : Fintype.card S ≤ Fintype.card (G.neighborSet v) := by
    change Fintype.card (↑(({hub} : Set (Fin k))ᶜ)) ≤ _
    rw [Fintype.card_compl_set, Fintype.card_fin, G.card_neighborSet_eq_degree]
    simpa using hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (i : Fin k) : Fin n := if h : i = hub then v else (e ⟨i, h⟩).val
  have fh : f hub = v := dite_eq_left rfl
  have hfa (i : Fin k) (hi : i ≠ hub) : G.Adj v (f i) := by
    simpa only [f, dite_eq_right hi, mem_neighborSet] using (e ⟨i, hi⟩).property
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = hub
    · subst i
      by_contra hj
      exact G.ne_of_adj (hfa j (Ne.symm hj)) (fh.symm.trans hij)
    by_cases hj : j = hub
    · subst j
      exact False.elim (G.ne_of_adj (hfa i hi) (fh.symm.trans hij.symm))
    · have he : e ⟨i, hi⟩ = e ⟨j, hj⟩ := by
        apply Subtype.ext
        simpa only [f, dite_eq_right hi, dite_eq_right hj] using hij
      exact congrArg (fun u : S => u.val) (e.injective he)
  · rw [hstar]
    intro i j hij
    obtain ⟨hn, hi | hj⟩ := starGraph_adj.mp hij
    · subst i
      rw [fh]
      exact hfa j hn.symm
    · subst j
      rw [fh]
      exact (hfa i hn).symm

#print axioms star_one_high_lks_ok

end LoeblKomlosSosDag.StarTreeOneHighVertexLksEliminator
