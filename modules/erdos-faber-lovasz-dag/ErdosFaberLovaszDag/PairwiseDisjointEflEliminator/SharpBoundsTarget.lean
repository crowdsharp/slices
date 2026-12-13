import ErdosFaberLovaszDag.Specs
import Mathlib.Data.Fintype.EquivFin

namespace ErdosFaberLovaszDag.PairwiseDisjointEflEliminator

open ErdosFaberLovaszDag.Specs

theorem pairwise_disjoint_efl_ok : PairwiseDisjointEflEliminatorSpec := by
  classical
  intro n m A hn hFamily hd
  let defaultColor : Fin n := ⟨0, hn⟩
  let localColor (i : Fin n) : ↥(A i) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simpa using hFamily.1 i)
  let color (v : Fin m) : Fin n :=
    if h : ∃ i, v ∈ A i then localColor h.choose ⟨v, h.choose_spec⟩ else defaultColor
  have onClique (i : Fin n) (v : Fin m) (hv : v ∈ A i) :
      color v = localColor i ⟨v, hv⟩ := by
    have hex : ∃ j, v ∈ A j := ⟨i, hv⟩
    have hi : hex.choose = i := by
      by_contra hne
      have hpos := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hex.choose_spec, hv⟩⟩
      exact (Nat.ne_of_gt hpos) (hd _ _ hne)
    simp only [color, dite_eq_left hex]
    have same : (⟨hex.choose, hex.choose_spec⟩ : {j : Fin n // v ∈ A j}) = ⟨i, hv⟩ :=
      Subtype.ext hi
    exact congrArg (fun j : {j : Fin n // v ∈ A j} => localColor j.val ⟨v, j.property⟩) same
  refine ⟨color, ?_⟩
  intro i u v hu hv huv heq
  rw [onClique i u hu, onClique i v hv] at heq
  exact huv (congrArg Subtype.val ((localColor i).injective heq))

#print axioms pairwise_disjoint_efl_ok

end ErdosFaberLovaszDag.PairwiseDisjointEflEliminator
