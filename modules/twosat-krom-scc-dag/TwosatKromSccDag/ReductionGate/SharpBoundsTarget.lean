import TwosatKromSccDag.Specs

open scoped Classical

namespace TwosatKromSccDag.ReductionGate


theorem reduction_gate_ok : TwosatKromSccDag.Specs.ReductionGateSpec := by
  intro necessary sufficient n m c₁ c₂
  exact ⟨necessary n m c₁ c₂, sufficient n m c₁ c₂⟩

end TwosatKromSccDag.ReductionGate
