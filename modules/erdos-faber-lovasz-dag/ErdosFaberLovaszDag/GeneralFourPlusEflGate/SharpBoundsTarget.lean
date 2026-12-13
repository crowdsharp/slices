import ErdosFaberLovaszDag.Specs

namespace ErdosFaberLovaszDag.GeneralFourPlusEflGate

open ErdosFaberLovaszDag.Specs

theorem general_four_plus_efl_gate_ok : GeneralFourPlusEflGateSpec := by
  classical
  intro disjoint hub small general n m hn A hsize hinter
  have hFamily : IsEflFamily n m A := ⟨hsize, hinter⟩
  by_cases hsmall : n ≤ 3
  · exact small n m A hn hsmall hFamily
  by_cases hd : ∀ i j, i ≠ j → (A i ∩ A j).card = 0
  · exact disjoint n m A hn hFamily hd
  by_cases hh : ∃ v₀, ∀ i, v₀ ∈ A i
  · obtain ⟨v₀, hv₀⟩ := hh
    exact hub n m A v₀ hn hFamily hv₀
  have hmeet : ∃ i j, i ≠ j ∧ (A i ∩ A j).card = 1 := by
    push Not at hd
    obtain ⟨i, j, hij, hpositive⟩ := hd
    exact ⟨i, j, hij, by have := hinter i j hij; omega⟩
  exact general n m A (by omega) hFamily hmeet hh

#print axioms general_four_plus_efl_gate_ok

end ErdosFaberLovaszDag.GeneralFourPlusEflGate
