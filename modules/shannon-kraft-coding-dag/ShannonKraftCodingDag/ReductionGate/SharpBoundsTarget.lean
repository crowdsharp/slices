import ShannonKraftCodingDag.Specs

open scoped Classical

namespace ShannonKraftCodingDag.ReductionGate


theorem reduction_gate_ok : ShannonKraftCodingDag.Specs.ReductionGateSpec := by
  intro converse kraft expected
  refine ⟨converse, ?_⟩
  intro M P ℓ hM hP hmass hℓ
  exact ⟨kraft M P ℓ hP hmass (fun i => (hℓ i).1),
    expected M P ℓ hM hP hmass (fun i => (hℓ i).2)⟩

end ShannonKraftCodingDag.ReductionGate
