import ErdosTernary2nDag.Specs

open scoped Classical

namespace ErdosTernary2nDag.SurvivingFourClassesBeyond100TernaryGate


theorem surviving_four_classes_ternary_gate_ok : ErdosTernary2nDag.Specs.SurvivingFourClassesBeyond100TernaryGateSpec := by
  intro hodd hres hprefix htail n hn
  change Specs.HasTernaryDigitTwo (2 ^ n)
  by_cases h : n ≤ 100
  · exact hprefix.2 n (by omega) h
  by_cases ho : n % 2 = 1
  · exact hodd n ho
  by_cases hr : n % 18 ∈ ({0, 2, 6, 8} : Finset ℕ)
  · exact htail n (by omega) hr
  · exact hres n hr

end ErdosTernary2nDag.SurvivingFourClassesBeyond100TernaryGate
