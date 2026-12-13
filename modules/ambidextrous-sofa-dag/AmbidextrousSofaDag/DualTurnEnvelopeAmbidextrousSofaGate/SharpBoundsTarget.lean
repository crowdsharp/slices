import AmbidextrousSofaDag.Specs

namespace AmbidextrousSofaDag.DualTurnEnvelopeAmbidextrousSofaGate

open Specs

theorem dual_turn_ambidex_sofa_gate_ok : DualTurnEnvelopeAmbidextrousSofaGateSpec := by
  intro rightCeiling envelope S hmeas hconn hr hl
  exact envelope S hmeas hconn (rightCeiling S hmeas hconn hr) hr hl

#print axioms dual_turn_ambidex_sofa_gate_ok

end AmbidextrousSofaDag.DualTurnEnvelopeAmbidextrousSofaGate
