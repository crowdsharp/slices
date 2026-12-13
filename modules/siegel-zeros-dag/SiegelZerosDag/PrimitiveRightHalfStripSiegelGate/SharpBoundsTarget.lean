import SiegelZerosDag.Specs

open scoped Classical

namespace SiegelZerosDag.PrimitiveRightHalfStripSiegelGate


theorem prim_right_strip_siegel_gate_ok : SiegelZerosDag.Specs.PrimitiveRightHalfStripSiegelGateSpec := by
  intro induce symmetry tail q _ χ s hqpos hs0 hs1 hzero
  obtain ⟨d, hd, ψ, _, hprim, hz⟩ := induce q χ s hqpos hs0 hs1 hzero
  have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hd.out
  exact @symmetry tail d hd ψ s hdpos hprim hs0 hs1 hz

end SiegelZerosDag.PrimitiveRightHalfStripSiegelGate
