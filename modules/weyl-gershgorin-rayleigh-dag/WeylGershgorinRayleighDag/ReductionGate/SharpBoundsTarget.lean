import WeylGershgorinRayleighDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace WeylGershgorinRayleighDag.ReductionGate


theorem reduction_gate_ok : WeylGershgorinRayleighDag.Specs.ReductionGateSpec := by
  intro upper lower cap n A E u v M R _ _ hR hsym hu hv hmaxu hmaxv hpert hrows
  refine ⟨abs_le.mpr ⟨?_, upper n A E u v M hu hmaxv hpert⟩, cap n A v R hR hsym hv hrows⟩
  linarith only [lower n A E u v M hv hmaxu hpert]

end WeylGershgorinRayleighDag.ReductionGate
