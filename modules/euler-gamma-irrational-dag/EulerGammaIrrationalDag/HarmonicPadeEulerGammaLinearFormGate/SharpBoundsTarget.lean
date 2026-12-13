import EulerGammaIrrationalDag.Specs

namespace EulerGammaIrrationalDag.HarmonicPadeEulerGammaLinearFormGate

theorem gamma_pade_gate_ok : Specs.HarmonicPadeEulerGammaLinearFormGateSpec := by
  intro _ _ criterion forms
  apply criterion
  intro ε hε
  obtain ⟨p, q, hq, hpos, hsmall⟩ := forms ε hε
  exact ⟨p, q, (show 1 ≤ 11 by decide).trans hq, hpos, hsmall⟩

#print axioms gamma_pade_gate_ok
end EulerGammaIrrationalDag.HarmonicPadeEulerGammaLinearFormGate
