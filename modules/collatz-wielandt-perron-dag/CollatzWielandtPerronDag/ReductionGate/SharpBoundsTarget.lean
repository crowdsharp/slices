import CollatzWielandtPerronDag.Specs

open scoped Classical

namespace CollatzWielandtPerronDag.ReductionGate


theorem reduction_gate_ok : CollatzWielandtPerronDag.Specs.ReductionGateSpec := by
  intro lower upper n A u x ρ hn _ hpos hleft
  exact ⟨lower n A u x ρ hn hpos hleft, upper n A u x ρ hn hpos hleft⟩

end CollatzWielandtPerronDag.ReductionGate
