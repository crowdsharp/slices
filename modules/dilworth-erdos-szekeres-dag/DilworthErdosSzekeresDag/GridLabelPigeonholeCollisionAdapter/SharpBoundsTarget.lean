import DilworthErdosSzekeresDag.Specs

namespace DilworthErdosSzekeresDag.GridLabelPigeonholeCollisionAdapter

theorem grid_pigeonhole_es_ok : Specs.GridLabelPigeonholeCollisionAdapterSpec := by
  classical
  intro a b L
  have h : ¬ Function.Injective L := by
    intro hi
    have hle := Fintype.card_le_of_injective L hi
    simp only [Fintype.card_fin, Fintype.card_prod] at hle
    omega
  have hpair : ∃ i j, L i = L j ∧ i ≠ j := by
    by_contra hh
    apply h
    intro i j hij
    by_contra hn
    exact hh ⟨i, j, hij, hn⟩
  obtain ⟨i, j, hij, hn⟩ := hpair
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact ⟨i, j, hlt, hij⟩
  · exact ⟨j, i, hgt, hij.symm⟩

end DilworthErdosSzekeresDag.GridLabelPigeonholeCollisionAdapter

#print axioms DilworthErdosSzekeresDag.GridLabelPigeonholeCollisionAdapter.grid_pigeonhole_es_ok
