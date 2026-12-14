import GracefulTreesDag.Specs

open scoped Classical

namespace GracefulTreesDag.FourPlusNonStarGracefulTreeGate


theorem four_plus_non_star_graceful_gate_ok : GracefulTreesDag.Specs.FourPlusNonStarGracefulTreeGateSpec := by

  intro star _path small frontier m adj hloop hsym hcount hconnected
  change Specs.IsGracefulLabeling m adj
  by_cases hm : m ≤ 3
  · exact small m adj hm hloop hsym hcount hconnected
  by_cases hs : ∃ c, ∀ v, v ≠ c → adj c v = true
  · obtain ⟨c, hc⟩ := hs
    exact star m adj c fun v hv => ⟨hc v hv, (hsym v c).trans (hc v hv)⟩
  · exact frontier m adj (by omega) hs hloop hsym hcount hconnected


end GracefulTreesDag.FourPlusNonStarGracefulTreeGate
