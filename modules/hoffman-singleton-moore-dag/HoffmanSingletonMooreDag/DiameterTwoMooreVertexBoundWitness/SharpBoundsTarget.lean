import HoffmanSingletonMooreDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

open scoped Classical

namespace HoffmanSingletonMooreDag.DiameterTwoMooreVertexBoundWitness


theorem diam_two_moore_cap_ok : HoffmanSingletonMooreDag.Specs.DiameterTwoMooreVertexBoundWitnessSpec := by
  classical
  intro n d adj hn _ hsym degree diameter
  let root : Fin n := ⟨0, hn⟩
  let N (x : Fin n) := Finset.univ.filter (fun y => adj x y = true)
  let T := (N root).biUnion (fun w => (N w).erase root)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ insert root (N root ∪ T) := by
    intro x _
    by_cases hx : x = root
    · exact Finset.mem_insert.mpr (Or.inl hx)
    · apply Finset.mem_insert_of_mem
      rcases diameter root x with h | h | ⟨w, hw, hxw⟩
      · exact (hx h.symm).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
            Finset.mem_erase.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩⟩⟩)
  have hT : T.card ≤ d * (d - 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hs : (∑ w ∈ N root, ((N w).erase root).card) = ∑ _w ∈ N root, (d - 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hmem : root ∈ N w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hsym w root).trans (Finset.mem_filter.mp hw).2⟩
      rw [Finset.card_erase_of_mem hmem, show (N w).card = d from degree w]
    rw [hs, Finset.sum_const, Nat.nsmul_eq_mul, show (N root).card = d from degree root]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hcap := hcard.trans (Finset.card_insert_le _ _)
  have hu := Finset.card_union_le (N root) T
  have hnroot : (N root).card = d := degree root
  have he : d + d*(d-1) = d^2 := by
    cases d with
    | zero => simp
    | succ d => simp [pow_two, Nat.mul_succ, Nat.add_comm]
  omega

end HoffmanSingletonMooreDag.DiameterTwoMooreVertexBoundWitness
