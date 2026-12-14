import SunflowerConjectureDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace SunflowerConjectureDag.DisjointPackingHittingSetAdapter


theorem disjoint_packing_hitting_set_ok : SunflowerConjectureDag.Specs.DisjointPackingHittingSetAdapterSpec := by

  intro r w _hr hw F _hne hUniform hNoFlower
  let pack := F.powerset.filter (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
  have hp0 : ∅ ∈ pack := by simp [pack]
  obtain ⟨P,hP,hMax⟩ := Finset.exists_max_image pack Finset.card ⟨∅,hp0⟩
  have hPsub : P ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hPair := (Finset.mem_filter.mp hP).2
  have hSmall : P.card ≤ r-1 := by
    by_contra! h
    obtain ⟨R,hRsub,hR⟩ := Finset.exists_subset_card_eq (by omega : r ≤ P.card)
    apply hNoFlower
    refine ⟨R,hRsub.trans hPsub,hR,∅,?_⟩
    intro A hA B hB he
    exact Finset.disjoint_iff_inter_eq_empty.mp (hPair A (hRsub hA) B (hRsub hB) he)
  let H := P.biUnion id
  have hH : H.card ≤ w*(r-1) := by
    calc
      _ ≤ ∑ A ∈ P, A.card := Finset.card_biUnion_le
      _ = P.card*w := by
        have hh (A) (hA : A ∈ P) := hUniform A (hPsub hA)
        simp [Finset.sum_congr rfl hh, Nat.nsmul_eq_mul]
      _ ≤ _ := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right w hSmall
  refine ⟨H,hH,?_⟩
  intro A hA
  by_contra hMiss
  have hDisj (B) (hB : B ∈ P) : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hMiss ⟨x,Finset.mem_inter.mpr ⟨hxA,Finset.mem_biUnion.mpr ⟨B,hB,hxB⟩⟩⟩
  have hNew : A ∉ P := by
    intro hAP
    have hA0 : A.Nonempty := Finset.card_pos.mp (by rw [hUniform A hA]; omega)
    obtain ⟨x,hx⟩ := hA0
    exact (Finset.disjoint_left.mp (hDisj A hAP)) hx hx
  have hAdd : insert A P ∈ pack := by
    apply Finset.mem_filter.mpr
    have hSub : insert A P ⊆ F := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hA
      · exact hPsub hB
    refine ⟨Finset.mem_powerset.mpr hSub,?_⟩
    intro B hB C hC hn
    rcases Finset.mem_insert.mp hB with hb | hB
    · subst B
      rcases Finset.mem_insert.mp hC with hEq | hC
      · subst C
        exact (hn rfl).elim
      · exact hDisj C hC
    · rcases Finset.mem_insert.mp hC with hEq | hC
      · subst C
        exact (hDisj B hB).symm
      · exact hPair B hB C hC hn
  have hcontra := hMax _ hAdd
  rw [Finset.card_insert_of_notMem hNew] at hcontra
  omega


end SunflowerConjectureDag.DisjointPackingHittingSetAdapter
