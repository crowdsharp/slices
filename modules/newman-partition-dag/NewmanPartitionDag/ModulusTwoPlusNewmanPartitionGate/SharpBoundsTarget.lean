import NewmanPartitionDag.Specs

namespace NewmanPartitionDag.ModulusTwoPlusNewmanPartitionGate

theorem mod2_plus_newman_gate_ok : Specs.ModulusTwoPlusNewmanPartitionGateSpec := by
  intro one rest M r N hM hr
  by_cases h : M = 1
  · subst M
    exact one r N hr
  · exact rest M r N (by omega) hr

#print axioms mod2_plus_newman_gate_ok
end NewmanPartitionDag.ModulusTwoPlusNewmanPartitionGate
