import W12MinimaxRidgeNsr10Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr10Dag.ReductionGate


theorem reduction_gate_ok : W12MinimaxRidgeNsr10Dag.Specs.ReductionGateSpec := by
  intro hid hcap htransfer d n θ prob ξ hθ _ hmass hmean hξ
  exact htransfer _ _ (hid d n θ prob ξ hmass hmean) (hcap _ _ hθ hξ)

end W12MinimaxRidgeNsr10Dag.ReductionGate
