import W12MinimaxRidgeNsr8Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr8Dag.ReductionGate


theorem reduction_gate_ok : W12MinimaxRidgeNsr8Dag.Specs.ReductionGateSpec := by
  intro hid hcap htransfer d n θ prob ξ hθ _ hmass hmean hξ
  exact htransfer _ _ (hid d n θ prob ξ hmass hmean) (hcap _ _ hθ hξ)

end W12MinimaxRidgeNsr8Dag.ReductionGate
