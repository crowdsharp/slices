import ProjectivePlanesPrimePowerDag.Specs

open scoped Classical

namespace ProjectivePlanesPrimePowerDag.NonPrimePowerTenPlusPlaneGate


theorem non_prime_power_ten_plus_plane_gate_ok : ProjectivePlanesPrimePowerDag.Specs.NonPrimePowerTenPlusPlaneGateSpec := by
  intro _ hsmall h6 htail q hq hplane
  by_cases h : q ≤ 9
  · exact hsmall.2 q hq h (fun he => h6 (he ▸ hplane))
  · by_contra hnp
    exact htail q (by omega) hnp hplane

end ProjectivePlanesPrimePowerDag.NonPrimePowerTenPlusPlaneGate
