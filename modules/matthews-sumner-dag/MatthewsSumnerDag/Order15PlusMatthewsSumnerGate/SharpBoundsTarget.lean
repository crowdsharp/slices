import MatthewsSumnerDag.Specs

namespace MatthewsSumnerDag.Order15PlusMatthewsSumnerGate

theorem n15_plus_matthews_sumner_gate_ok : Specs.Order15PlusMatthewsSumnerGateSpec := by
  intro small large n G clawFree connected
  by_cases h : n ≤ 14
  · exact small n G h clawFree connected
  · exact large n G (by omega) clawFree connected

#print axioms n15_plus_matthews_sumner_gate_ok
end MatthewsSumnerDag.Order15PlusMatthewsSumnerGate
