import GyarfasLehelTreesDag.Specs

namespace GyarfasLehelTreesDag.SixPlusGeneralTreesGyarfasLehelGate

theorem six_plus_gl_trees_gate_ok : Specs.SixPlusGeneralTreesGyarfasLehelGateSpec := by
  intro _ small _ large n T hT
  by_cases hn : n ≤ 5
  · exact small n hn T hT
  · exact large n (by omega) T hT

#print axioms six_plus_gl_trees_gate_ok
end GyarfasLehelTreesDag.SixPlusGeneralTreesGyarfasLehelGate
