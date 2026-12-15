import VcgTruthfulMechanismDag.Specs

open scoped Classical

namespace VcgTruthfulMechanismDag.ReductionGate


theorem reduction_gate_ok : VcgTruthfulMechanismDag.Specs.ReductionGateSpec := by
  intro hnon hir hic n K v b ωT ωL ωN hK hv hL hT hN i
  exact ⟨hnon n K b ωT ωN hN i, hir n K v b ωT ωN hv hT i,
    hic n K v b ωT ωL ωN hT i⟩

end VcgTruthfulMechanismDag.ReductionGate
