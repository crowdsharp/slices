import LonelyRunnerDag.Specs

open scoped Classical

namespace LonelyRunnerDag.ThreePlusNonLacunaryRunnersGate


theorem three_plus_runners_gate_ok : LonelyRunnerDag.Specs.ThreePlusNonLacunaryRunnersGateSpec := by
  intro _ hsmall hlacunary htail k v hk hv hi
  change Specs.HasLonelyTime v
  by_cases hs : k ≤ 2
  · exact hsmall k v hk hs hv hi
  by_cases hl : ∀ i j : Fin k, i < j → (k+1)*v i ≤ v j
  · exact hlacunary k v hk hv hl
  · exact htail k v (by omega) hv hi

end LonelyRunnerDag.ThreePlusNonLacunaryRunnersGate
