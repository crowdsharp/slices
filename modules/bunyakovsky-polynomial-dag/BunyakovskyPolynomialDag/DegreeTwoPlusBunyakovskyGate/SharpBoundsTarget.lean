import BunyakovskyPolynomialDag.Specs

open scoped Classical

namespace BunyakovskyPolynomialDag.DegreeTwoPlusBunyakovskyGate


theorem deg_two_plus_bunyakovsky_gate_ok : BunyakovskyPolynomialDag.Specs.DegreeTwoPlusBunyakovskyGateSpec := by
  intro _ _ hlin htail P hirr hdeg hpos hdiv N
  by_cases hd : P.natDegree = 1
  · exact hlin P hirr hd hpos hdiv N
  · exact htail P hirr (by omega) hpos hdiv N

end BunyakovskyPolynomialDag.DegreeTwoPlusBunyakovskyGate
