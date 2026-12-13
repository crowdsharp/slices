import StahlKneserMultiDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace StahlKneserMultiDag.SingletonKOneCompleteGraphStahlEliminator

open scoped BigOperators

theorem k1_complete_stahl_ok : Specs.SingletonKOneCompleteGraphStahlEliminatorSpec := by
  intro n s m φ hn hs hcard hdisj
  let colors (i : Fin n) := φ {i}
  have pairwise : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint colors := by
    intro i hi j hj hij
    exact hdisj _ _ (Finset.card_singleton _) (Finset.card_singleton _) (Finset.disjoint_singleton.mpr hij)
  have cardColors (i : Fin n) : (colors i).card = s := hcard _ (Finset.card_singleton _)
  have hu := Finset.card_le_univ (Finset.univ.biUnion colors)
  rw [Finset.card_biUnion pairwise, Fintype.card_fin] at hu
  simp only [cardColors,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hu
  have hsn : 2 ≤ s * n := hn.trans (by
    simpa using Nat.mul_le_mul_right n hs)
  simp only [Nat.div_one,Nat.mod_one,zero_add,mul_one]
  rw [show s-1+1 = s by omega, Nat.sub_add_cancel hsn]
  simpa only [Nat.mul_comm] using hu

#print axioms k1_complete_stahl_ok
end StahlKneserMultiDag.SingletonKOneCompleteGraphStahlEliminator
