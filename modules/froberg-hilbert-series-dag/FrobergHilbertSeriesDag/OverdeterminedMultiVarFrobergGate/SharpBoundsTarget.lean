import FrobergHilbertSeriesDag.Specs

namespace FrobergHilbertSeriesDag.OverdeterminedMultiVarFrobergGate

open Specs

theorem m2_overdet_froberg_gate_ok : OverdeterminedMultiVarFrobergGateSpec := by
  intro hcomplete hone hlinear hrest m s d hm hd
  by_cases hsm : s ≤ m
  · exact hcomplete m s d hm hsm hd
  by_cases hm1 : m = 1
  · subst m
    exact hone s d hd
  by_cases hlin : ∀ i, d i = 1
  · exact hlinear m s d hm hlin
  · have hnot : ∃ i, d i ≠ 1 := not_forall.mp hlin
    obtain ⟨i, hi⟩ := hnot
    exact hrest m s d (by omega) (by omega) hd ⟨i, by have := hd i; omega⟩

#print axioms m2_overdet_froberg_gate_ok

end FrobergHilbertSeriesDag.OverdeterminedMultiVarFrobergGate
