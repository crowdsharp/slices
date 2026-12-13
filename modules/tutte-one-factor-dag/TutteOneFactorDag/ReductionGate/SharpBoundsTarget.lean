import TutteOneFactorDag.Specs

open scoped Classical

namespace TutteOneFactorDag.ReductionGate


theorem reduction_gate_ok : TutteOneFactorDag.Specs.ReductionGateSpec := by
  intro necessity sufficiency m adj hloop hsym
  exact ⟨necessity m adj hloop hsym, sufficiency m adj hloop hsym⟩

end TutteOneFactorDag.ReductionGate
