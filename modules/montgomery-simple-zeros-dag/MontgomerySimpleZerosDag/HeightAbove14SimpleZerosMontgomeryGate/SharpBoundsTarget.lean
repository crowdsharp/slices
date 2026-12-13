import MontgomerySimpleZerosDag.Specs

namespace MontgomerySimpleZerosDag.HeightAbove14SimpleZerosMontgomeryGate

open Specs

theorem im_gt14_simple_zeros_gate_ok : HeightAbove14SimpleZerosMontgomeryGateSpec := by
  intro hreal hreflect hlow htail
  apply hreflect hreal
  intro s hr hr1 hi hz
  by_cases h14 : s.im ≤ 14
  · exact False.elim (hlow s hr hr1 hi h14 hz)
  exact htail s hr hr1 (lt_of_not_ge h14) hz

#print axioms im_gt14_simple_zeros_gate_ok

end MontgomerySimpleZerosDag.HeightAbove14SimpleZerosMontgomeryGate
