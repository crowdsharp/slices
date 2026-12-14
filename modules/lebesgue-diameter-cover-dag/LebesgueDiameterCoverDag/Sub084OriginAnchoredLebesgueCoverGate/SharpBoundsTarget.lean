import LebesgueDiameterCoverDag.Specs

namespace LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate

theorem sub084_lebesgue_cover_gate_ok : Specs.Sub084OriginAnchoredLebesgueCoverGateSpec := by
  intro h K hK hv hcover
  apply h K hK hv
  intro m S h₀ hd
  exact hcover m S hd

end LebesgueDiameterCoverDag.Sub084OriginAnchoredLebesgueCoverGate
