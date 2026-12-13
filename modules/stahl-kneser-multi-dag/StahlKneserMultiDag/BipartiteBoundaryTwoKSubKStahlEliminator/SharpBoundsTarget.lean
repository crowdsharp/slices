import StahlKneserMultiDag.Specs
import Mathlib.Data.Fintype.Card

namespace StahlKneserMultiDag.BipartiteBoundaryTwoKSubKStahlEliminator

theorem n2k_sub_k_stahl_ok : Specs.BipartiteBoundaryTwoKSubKStahlEliminatorSpec := by
  intro k s m φ hk hs hsk hcard hdisj
  have hku : k ≤ (Finset.univ : Finset (Fin (2*k))).card := by simp; omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hku
  have hAc : Aᶜ.card = k := by rw [Finset.card_compl,Fintype.card_fin,hA]; omega
  have hAB : Disjoint A Aᶜ := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_compl.mp hb) ha)
  have hsum := Finset.card_le_univ (φ A ∪ φ Aᶜ)
  rw [Finset.card_union_of_disjoint (hdisj A Aᶜ hA hAc hAB), hcard A hA, hcard Aᶜ hAc,
    Fintype.card_fin] at hsum
  dsimp
  have ht : s-1 < k := by omega
  rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
  omega

#print axioms n2k_sub_k_stahl_ok
end StahlKneserMultiDag.BipartiteBoundaryTwoKSubKStahlEliminator
