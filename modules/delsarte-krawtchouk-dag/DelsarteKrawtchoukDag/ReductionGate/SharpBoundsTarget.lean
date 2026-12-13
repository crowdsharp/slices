import DelsarteKrawtchoukDag.Specs

namespace DelsarteKrawtchoukDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro shell factor squares n k code hk
  dsimp
  simp_rw [fun u v => shell n k u v hk, factor n]
  exact squares n code _

#print axioms reduction_gate_ok
end DelsarteKrawtchoukDag.ReductionGate
