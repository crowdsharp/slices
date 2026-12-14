import SumProductExponentDag.Specs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

open scoped Classical

namespace SumProductExponentDag.OrderedChainTwoCardMinusOneFloorWitness

open SumProductExponentDag.Specs
theorem ordered_chain_sumset_floor_ok : SumProductExponentDag.Specs.OrderedChainTwoCardMinusOneFloorWitnessSpec := by
  intro A
  by_cases hA : A.Nonempty
  · let lo := A.min' hA
    let hi := A.max' hA
    have hlo : lo ∈ A := A.min'_mem hA
    have hhi : hi ∈ A := A.max'_mem hA
    let first := A.image (fun y => lo+y)
    let second := (A.erase lo).image (fun x => x+hi)
    have hDisjoint : Disjoint first second := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz'
      have hyhi : y ≤ hi := A.le_max' _ hy
      obtain ⟨hxne,hxA⟩ := Finset.mem_erase.mp hx
      have hlox : lo < x := lt_of_le_of_ne (A.min'_le _ hxA) (Ne.symm hxne)
      have hh := add_lt_add_of_lt_of_le hlox hyhi
      rw [hyz,hxz] at hh
      exact lt_irrefl z hh
    have hSub : first ∪ second ⊆ A.biUnion (fun x => A.image (fun y => x+y)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_biUnion.mpr ⟨lo,hlo,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_biUnion.mpr
          ⟨x,(Finset.mem_erase.mp hx).2,Finset.mem_image.mpr ⟨hi,hhi,rfl⟩⟩
    have hFirst : first.card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    have hSecond : second.card = A.card-1 := by
      dsimp [second]
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
        Finset.card_erase_of_mem hlo]
    have hBound : (first ∪ second).card ≤ sumProdMax A :=
      (Finset.card_le_card hSub).trans (le_max_left _ _)
    rw [Finset.card_union_of_disjoint hDisjoint,hFirst,hSecond] at hBound
    have hPos := Finset.card_pos.mpr hA
    exact ⟨by omega,fun _ => by omega⟩
  · have hZero : A.card = 0 := Nat.eq_zero_of_not_pos (Finset.card_pos.not.mpr hA)
    rw [hZero]
    exact ⟨Nat.zero_le _,fun h => by omega⟩


end SumProductExponentDag.OrderedChainTwoCardMinusOneFloorWitness
