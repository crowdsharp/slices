import W12PlantedFiedlerM6Dag.Specs

open scoped Classical

namespace W12PlantedFiedlerM6Dag.ReductionGate


theorem reduction_gate_ok : W12PlantedFiedlerM6Dag.Specs.ReductionGateSpec := by
  intro hintra hcross hbound u v hmean
  obtain ⟨hu, huId⟩ := hintra u
  obtain ⟨hv, hvId⟩ := hintra v
  exact hbound _ _ _ _ _ _ _ hmean hu hv huId hvId (hcross u v)

end W12PlantedFiedlerM6Dag.ReductionGate
