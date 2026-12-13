import RiemannSiegelDag.Specs

namespace RiemannSiegelDag.AsymptoticGabckeAbove1000RiemannSiegelGate

theorem rs_gabcke_above1000_gate_ok : Specs.AsymptoticGabckeAbove1000RiemannSiegelGateSpec := by
  intro _ _ compact high t ht
  refine ⟨Nat.floor (Real.sqrt (t / (2 * Real.pi))), rfl, ?_⟩
  by_cases hb : t ≤ 1000
  · exact compact t ht hb
  · exact high t (lt_of_not_ge hb)

#print axioms rs_gabcke_above1000_gate_ok

end RiemannSiegelDag.AsymptoticGabckeAbove1000RiemannSiegelGate
