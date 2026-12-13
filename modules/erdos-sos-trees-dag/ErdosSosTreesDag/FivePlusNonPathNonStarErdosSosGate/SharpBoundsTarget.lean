import ErdosSosTreesDag.Specs

open scoped Classical

namespace ErdosSosTreesDag.FivePlusNonPathNonStarErdosSosGate


theorem k5_nonpath_nonstar_es_gate_ok : ErdosSosTreesDag.Specs.FivePlusNonPathNonStarErdosSosGateSpec := by
  intro hPath hStar hSmall hLarge n k G T hk hc he hG
  by_cases hSmallOrder : k ≤ 4
  · exact hSmall hPath hStar n k G T hk hSmallOrder hc he hG
  by_cases hDegrees : ∀ u, T.degree u ≤ 2
  · exact hPath n k G T hk hc he hDegrees hG
  by_cases hHub : ∃ hub : Fin k, ∀ u : Fin k, u ≠ hub → T.Adj hub u
  · exact hStar n k G T hk hc he hHub hG
  · have hVertex : ∃ u, 3 ≤ T.degree u := by
      push_neg at hDegrees
      obtain ⟨u, hu⟩ := hDegrees
      exact ⟨u, by omega⟩
    exact hLarge n k G T (by omega) hc he hVertex hHub hG

end ErdosSosTreesDag.FivePlusNonPathNonStarErdosSosGate
