import BooleanFourierPoincareDag.Specs

open scoped Classical

namespace BooleanFourierPoincareDag.ReductionGate


theorem reduction_gate_ok : BooleanFourierPoincareDag.Specs.ReductionGateSpec := by
  intro parseval influence variance n f
  have hp := parseval n f
  have hi := influence n f
  exact ⟨hp, hi, (variance n f hp).trans_eq hi.symm⟩

end BooleanFourierPoincareDag.ReductionGate
