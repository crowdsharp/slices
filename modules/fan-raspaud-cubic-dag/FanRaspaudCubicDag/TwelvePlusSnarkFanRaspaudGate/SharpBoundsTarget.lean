import FanRaspaudCubicDag.Specs

namespace FanRaspaudCubicDag.TwelvePlusSnarkFanRaspaudGate

open Specs

theorem n6_snark_fan_raspaud_gate_ok : TwelvePlusSnarkFanRaspaudGateSpec := by
  intro colorable small ten large n adj hn hg
  by_cases hs : n ≤ 4
  · exact small n adj hn hs hg
  by_cases ht : n = 5
  · subst n
    exact ten adj hg
  by_cases hc : ∃ c : Fin (2 * n) → Fin (2 * n) → Fin 3,
      (∀ u v, adj u v = true → c u v = c v u) ∧
      (∀ u v w, adj u v = true → adj u w = true → v ≠ w → c u v ≠ c u w)
  · exact colorable n adj hn hg hc
  · exact large n adj (by omega) hg hc

#print axioms n6_snark_fan_raspaud_gate_ok

end FanRaspaudCubicDag.TwelvePlusSnarkFanRaspaudGate
