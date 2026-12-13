import Lychrel196OrbitDag.Specs

open scoped Classical

namespace Lychrel196OrbitDag.BeyondThirtyStepsLychrel196Gate


theorem beyond30_lychrel196_gate_ok : Lychrel196OrbitDag.Specs.BeyondThirtyStepsLychrel196GateSpec := by
  intro _ _ hfirst htail k
  by_cases h : k ≤ 30
  · exact hfirst k h
  · exact htail k (by omega)

end Lychrel196OrbitDag.BeyondThirtyStepsLychrel196Gate
