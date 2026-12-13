import KissingNumberDim5Dag.Specs

namespace KissingNumberDim5Dag.FortyOneKissingExclusionGate

theorem forty_one_kissing_5d_gate_ok : Specs.FortyOneKissingExclusionGateSpec := by
  intro _ _ _ exclude
  exact exclude

#print axioms forty_one_kissing_5d_gate_ok
end KissingNumberDim5Dag.FortyOneKissingExclusionGate
