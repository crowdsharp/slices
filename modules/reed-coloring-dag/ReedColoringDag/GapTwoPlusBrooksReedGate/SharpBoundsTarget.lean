import ReedColoringDag.Specs

namespace ReedColoringDag.GapTwoPlusBrooksReedGate

open Specs

theorem gap_two_plus_reed_gate_ok : ReedColoringDag.Specs.GapTwoPlusBrooksReedGateSpec := by
  intro hhigh hsmall hbrooks hgap n Δ ω adj hn hω hdiag hsym hdegree hclique
  have hbounds : IsMaxDegAndCliqueBounded n Δ ω adj := ⟨hdiag, hsym, hdegree, hclique⟩
  by_cases h₁ : Δ ≤ ω
  · exact hhigh n Δ ω adj hn hω h₁ hbounds
  by_cases h₂ : Δ ≤ 2
  · exact hsmall n Δ ω adj hn hω h₂ hbounds
  by_cases h₃ : Δ = ω + 1
  · exact hbrooks n Δ ω adj hn (by omega) h₃ hbounds
  exact hgap n Δ ω adj hn hω (by omega) (by omega) hbounds

#print axioms gap_two_plus_reed_gate_ok

end ReedColoringDag.GapTwoPlusBrooksReedGate
