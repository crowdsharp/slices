import LebesgueDiameterCoverDag.Specs

namespace LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate

open Specs

theorem sub084_lebesgue_cover_gate_ok : Sub084OriginAnchoredLebesgueCoverGateSpec := by
  intro anchored K hconv hvol hcover
  exact anchored K hconv hvol (fun m S _ hdiam => hcover m S hdiam)

#print axioms sub084_lebesgue_cover_gate_ok

end LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate
