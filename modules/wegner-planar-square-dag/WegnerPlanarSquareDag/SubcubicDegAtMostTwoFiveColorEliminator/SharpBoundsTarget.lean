import WegnerPlanarSquareDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace WegnerPlanarSquareDag.SubcubicDegAtMostTwoFiveColorEliminator

/- Greedy distance-two coloring adapted from kernel-accepted CrowdSharp lemma #4959
   by albenweeks, lemma-wegner-max-degree-d-trivial-square-bound.
   Here the input degree bound is specialized to two. -/
private theorem colorWithLists {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (R : V → V → Prop) (symm : ∀ {u v}, R u v → R v u)
    (neighbors : V → Finset V) (contains : ∀ {u v}, R u v → v ∈ neighbors u)
    (small : ∀ u, (neighbors u).card < k+1) :
    ∃ f : V → Fin (k+1), ∀ u v, u ≠ v → R u v → f u ≠ f v := by
  classical
  have partialColor (S : Finset V) : ∃ f : V → Fin (k+1),
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → f u ≠ f v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert w S hw ih =>
      obtain ⟨f,hf⟩ := ih
      have hcard : ((neighbors w).image f).card < (Finset.univ : Finset (Fin (k+1))).card := by
        simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_image_le.trans_lt (small w)
      obtain ⟨c,_,unused⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have fresh {v} (h : R w v) : c ≠ f v := fun he =>
        unused (he ▸ Finset.mem_image_of_mem f (contains h))
      refine ⟨Function.update f w c,?_⟩
      intro u hu v hv hne h
      by_cases eu : u = w
      · subst u
        simpa [Function.update_of_ne hne.symm] using fresh h
      · by_cases ev : v = w
        · subst v
          simpa [Function.update_of_ne eu] using (fresh (symm h)).symm
        · simpa [Function.update_of_ne eu,Function.update_of_ne ev] using
            hf u ((Finset.mem_insert.mp hu).resolve_left eu) v ((Finset.mem_insert.mp hv).resolve_left ev) hne h
  obtain ⟨f,h⟩ := partialColor Finset.univ
  exact ⟨f,fun u v => h u (Finset.mem_univ _) v (Finset.mem_univ _)⟩

private theorem squareColor (n d : ℕ) (G : SimpleGraph (Fin n))
    (deg : ∀ v, G.degree v ≤ d) :
    ∃ f : Fin n → Fin (d*d+1), ∀ u v, u ≠ v →
      (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) → f u ≠ f v := by
  classical
  let R (u v : Fin n) := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  let row (u w : Fin n) := insert w ((G.neighborFinset w).erase u)
  let neighbors (u : Fin n) := (G.neighborFinset u).biUnion (row u)
  have contains {u v} (h : R u v) : v ∈ neighbors u := by
    obtain ⟨hn,h | ⟨w,hw,hv⟩⟩ := h
    · exact Finset.mem_biUnion.mpr ⟨v,(G.mem_neighborFinset _ _).mpr h,Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨w,(G.mem_neighborFinset _ _).mpr hw,Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hn.symm,(G.mem_neighborFinset _ _).mpr hv⟩)⟩
  have card (u : Fin n) : (neighbors u).card < d*d+1 := by
    have rowBound (w : Fin n) (hw : w ∈ G.neighborFinset u) : (row u w).card ≤ d := by
      have hu := (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hw).symm
      exact ((Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one hu)).trans
        (by simpa only [G.card_neighborFinset_eq_degree] using deg w)
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ w ∈ G.neighborFinset u, (row u w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset u, d := Finset.sum_le_sum (fun w hw => rowBound w hw)
      _ ≤ d*d := by simpa [G.card_neighborFinset_eq_degree] using Nat.mul_le_mul_right d (deg u)
  have symm {u v} (h : R u v) : R v u := by
    obtain ⟨hn,hh | ⟨w,a,b⟩⟩ := h
    · exact ⟨hn.symm,Or.inl hh.symm⟩
    · exact ⟨hn.symm,Or.inr ⟨w,b.symm,a.symm⟩⟩
  obtain ⟨f,h⟩ := colorWithLists R symm neighbors contains card
  exact ⟨f,fun u v ne rel => h u v ne ⟨ne,rel⟩⟩

theorem deg_le2_five_color_wegner_ok : WegnerPlanarSquareDag.Specs.SubcubicDegAtMostTwoFiveColorEliminatorSpec := by
  classical
  intro n d G hd hdeg
  have deg (v : Fin n) : G.degree v ≤ 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    simpa only [SimpleGraph.neighborFinset_eq_filter] using hdeg v
  obtain ⟨f, hf⟩ := squareColor n 2 G deg
  have hcap : 5 ≤ Specs.wegnerBound d := by
    unfold Specs.wegnerBound
    split_ifs <;> omega
  refine ⟨fun v => ⟨(f v).val, (f v).isLt.trans_le hcap⟩, ?_⟩
  intro u v hne hrel heq
  exact hf u v hne hrel (Fin.ext (congrArg (fun c : Fin (Specs.wegnerBound d) => c.val) heq))

end WegnerPlanarSquareDag.SubcubicDegAtMostTwoFiveColorEliminator
