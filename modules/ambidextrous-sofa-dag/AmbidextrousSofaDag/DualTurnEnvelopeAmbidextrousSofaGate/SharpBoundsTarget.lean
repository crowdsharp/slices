import AmbidextrousSofaDag.Specs

open scoped Classical

namespace AmbidextrousSofaDag.DualTurnEnvelopeAmbidextrousSofaGate


theorem dual_turn_ambidex_sofa_gate_ok : AmbidextrousSofaDag.Specs.DualTurnEnvelopeAmbidextrousSofaGateSpec := by
  intro area bothTurns
  unfold Specs.ApexTargetSpec
  dsimp only
  intro S hMeas hConn hRight hLeft
  exact bothTurns S hMeas hConn (area S hMeas hConn hRight) hRight hLeft

end AmbidextrousSofaDag.DualTurnEnvelopeAmbidextrousSofaGate
