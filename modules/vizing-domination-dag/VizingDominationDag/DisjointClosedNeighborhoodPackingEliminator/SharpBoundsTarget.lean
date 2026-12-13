import VizingDominationDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace VizingDominationDag.DisjointClosedNeighborhoodPackingEliminator


theorem bartsalkin_german_packing_ok : VizingDominationDag.Specs.DisjointClosedNeighborhoodPackingEliminatorSpec := by
  intro m n G H kG kH D P _ hP hdisj hH hD
  classical
  let fiber (p : Fin m) := D.filter (fun z => z.1 = p ∨ G p z.1 = true)
  have lower (p : Fin m) : kH ≤ (fiber p).card := by
    let E := (fiber p).image Prod.snd
    have memE (u : Fin m) (v : Fin n) (hm : (u,v) ∈ D) (hn : u = p ∨ G p u = true) :
        v ∈ E := by
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨hm,hn⟩,rfl⟩
    have hE := hH E (by
      intro v
      rcases hD p v with h | ⟨u,hu,ha⟩ | ⟨v',hv,ha⟩
      · exact Or.inl (memE p v h (Or.inl rfl))
      · exact Or.inl (memE u v hu (Or.inr ha))
      · exact Or.inr ⟨v',memE p v' hv (Or.inl rfl),ha⟩)
    have hc : E.card ≤ (fiber p).card := Finset.card_image_le
    exact Nat.le_trans hE hc
  have hpair : (P : Set (Fin m)).PairwiseDisjoint fiber := by
    intro p hp q hq hpq
    change Disjoint (fiber p) (fiber q)
    rw [Finset.disjoint_left]
    intro z hz hqz
    exact hdisj p hp q hq hpq z.1 ⟨(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hqz).2⟩
  have hunion : P.biUnion fiber ⊆ D := by
    intro z hz
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hp).1
  calc
    kG*kH = ∑ p ∈ P, kH := by simp [hP, Nat.nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, (fiber p).card := Finset.sum_le_sum (fun p _ => lower p)
    _ = (P.biUnion fiber).card := (Finset.card_biUnion hpair).symm
    _ ≤ D.card := Finset.card_le_card hunion

end VizingDominationDag.DisjointClosedNeighborhoodPackingEliminator
