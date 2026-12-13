import RamseyR55ExactDag.Specs

namespace RamseyR55ExactDag.Degree18To24FortyThreeRamseyGate

open Specs

theorem deg18_24_43_r55_gate_ok : Degree18To24FortyThreeRamseyGateSpec := by
  intro lower outside _ inside
  refine ⟨lower, fun G => ?_⟩
  classical
  by_cases h : ∃ v : Fin 43, G.degree v < 18 ∨ 24 < G.degree v
  · exact outside.2 G h
  · apply inside G
    intro v
    have hv : ¬ (G.degree v < 18 ∨ 24 < G.degree v) := fun hd => h ⟨v, hd⟩
    omega

#print axioms deg18_24_43_r55_gate_ok

end RamseyR55ExactDag.Degree18To24FortyThreeRamseyGate
