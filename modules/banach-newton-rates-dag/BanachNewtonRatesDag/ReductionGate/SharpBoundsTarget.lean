import BanachNewtonRatesDag.Specs

open scoped Classical

namespace BanachNewtonRatesDag.ReductionGate


theorem reduction_gate_ok : BanachNewtonRatesDag.Specs.ReductionGateSpec := by
  intro banach newton
  exact ⟨banach, newton⟩

end BanachNewtonRatesDag.ReductionGate
