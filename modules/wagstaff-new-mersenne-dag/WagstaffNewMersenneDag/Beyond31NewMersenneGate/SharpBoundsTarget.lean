import WagstaffNewMersenneDag.Specs

open scoped Classical

namespace WagstaffNewMersenneDag.Beyond31NewMersenneGate


theorem beyond_31_new_mersenne_gate_ok : WagstaffNewMersenneDag.Specs.Beyond31NewMersenneGateSpec := by
  intro _ small special tail p hp hprime hshape
  by_cases hs : p ≤ 31
  · exact small p hp hs hprime hshape
  by_cases he : p = 67
  · subst p
    exact special.2.2.2.2
  · exact tail p (by omega) he hprime hshape

end WagstaffNewMersenneDag.Beyond31NewMersenneGate
