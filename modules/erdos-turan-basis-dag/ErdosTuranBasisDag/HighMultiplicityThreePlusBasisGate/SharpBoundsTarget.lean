import ErdosTuranBasisDag.Specs

open scoped Classical

namespace ErdosTuranBasisDag.HighMultiplicityThreePlusBasisGate


theorem high_mult_three_plus_basis_gate_ok : ErdosTuranBasisDag.Specs.HighMultiplicityThreePlusBasisGateSpec := by
  intro _ _ hOdd hLarge A hA M
  by_cases hM : 3 ≤ M
  · exact hLarge A hA M hM
  · exact ⟨1, (show M ≤ 2 by omega).trans (hOdd A hA 0).2⟩

end ErdosTuranBasisDag.HighMultiplicityThreePlusBasisGate
