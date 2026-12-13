import FortunePrimorialDag.Specs

open scoped Classical

namespace FortunePrimorialDag.SuperQuadraticGapFortuneGate


theorem super_quadratic_fortune_gate_ok : FortunePrimorialDag.Specs.SuperQuadraticGapFortuneGateSpec := by
  intro hsmall hquad hprefix hlarge p m hp hm _ hprime hmin
  by_cases hp' : p ≤ 13
  · exact hprefix p m hp hp' hm hprime hmin
  by_cases hm' : m < (p+1)^2
  · exact hquad hsmall p m hp hm hm' hprime
  · exact hlarge p m hp (by omega) (by omega) hprime hmin

end FortunePrimorialDag.SuperQuadraticGapFortuneGate
