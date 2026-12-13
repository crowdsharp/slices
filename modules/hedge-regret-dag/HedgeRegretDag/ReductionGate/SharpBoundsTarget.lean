import HedgeRegretDag.Specs

open scoped Classical

namespace HedgeRegretDag.ReductionGate


theorem reduction_gate_ok : HedgeRegretDag.Specs.ReductionGateSpec := by
  intro potential eval N T ℓ hN hT hℓ η w i
  obtain ⟨hη, he⟩ := eval N T hN hT
  exact (potential N T ℓ η hN hT hη hℓ i).trans_eq he

end HedgeRegretDag.ReductionGate
