import PiltzDivisorThreeDag.Specs

open scoped Classical

namespace PiltzDivisorThreeDag.SubTwoThirdsPiltzDivisorGate


theorem sub_2thirds_piltz_gate_ok : PiltzDivisorThreeDag.Specs.SubTwoThirdsPiltzDivisorGateSpec := by
  rintro _ ⟨c2, c1, c0, hclassical⟩ _ hsmall ε hpos
  rcases lt_or_ge ε (1 / 3 : ℝ) with hlt | hge
  · exact hsmall ε hpos hlt
  · obtain ⟨C, hC, h⟩ := hclassical ε hge
    exact ⟨c2, c1, c0, C, hC, h⟩

end PiltzDivisorThreeDag.SubTwoThirdsPiltzDivisorGate
