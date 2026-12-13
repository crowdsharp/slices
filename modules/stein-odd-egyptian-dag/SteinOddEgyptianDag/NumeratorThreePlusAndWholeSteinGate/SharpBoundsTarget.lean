import SteinOddEgyptianDag.Specs

open scoped Classical

namespace SteinOddEgyptianDag.NumeratorThreePlusAndWholeSteinGate


theorem num3_plus_stein_gate_ok : SteinOddEgyptianDag.Specs.NumeratorThreePlusAndWholeSteinGateSpec := by
  rintro hone htwo ⟨hwhole, hlarge⟩ a b ha hb hodd
  by_cases hb1 : b = 1
  · subst b
    exact hwhole a ha
  · have hb3 : 3 ≤ b := by omega
    by_cases ha1 : a = 1
    · subst a
      exact hone b hb3 hodd
    · by_cases ha2 : a = 2
      · subst a
        exact htwo b hb3 hodd
      · exact hlarge a b (by omega) hb3 hodd

end SteinOddEgyptianDag.NumeratorThreePlusAndWholeSteinGate
