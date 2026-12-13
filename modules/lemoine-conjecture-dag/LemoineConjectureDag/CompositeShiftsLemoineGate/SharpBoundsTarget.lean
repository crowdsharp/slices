import LemoineConjectureDag.Specs

namespace LemoineConjectureDag.CompositeShiftsLemoineGate

open Specs

theorem composite_shifts_lemoine_gate_ok : CompositeShiftsLemoineGateSpec := by
  intro hshift hsmall hmedium htail n hn ho
  by_cases h5 : n ≤ 5001
  · exact hsmall n hn h5 ho
  by_cases h10 : n ≤ 10001
  · exact hmedium n (by omega) h10 ho
  by_cases h3p : Nat.Prime ((n - 3) / 2)
  · exact hshift n (by omega) ho (Or.inl h3p)
  by_cases h5p : Nat.Prime ((n - 5) / 2)
  · exact hshift n (by omega) ho (Or.inr h5p)
  exact htail n (by omega) ho h3p h5p

#print axioms composite_shifts_lemoine_gate_ok

end LemoineConjectureDag.CompositeShiftsLemoineGate
