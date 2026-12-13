import GrahamMaxcutApproxDag.Specs

open scoped Classical

namespace GrahamMaxcutApproxDag.ReductionGate


theorem reduction_gate_ok : GrahamMaxcutApproxDag.Specs.ReductionGateSpec := by
  intro scheduling maxcut
  exact ⟨scheduling, maxcut⟩

end GrahamMaxcutApproxDag.ReductionGate
