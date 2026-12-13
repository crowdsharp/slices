import MaxflowMincutDualityDag.Specs

open scoped Classical

namespace MaxflowMincutDualityDag.ReductionGate


theorem reduction_gate_ok : MaxflowMincutDualityDag.Specs.ReductionGateSpec := by
  intro hflux hweak hsat n s t cap flow S hs ht hcap hcon
  have h := hflux n s t flow S hs ht hcon
  exact ⟨h, h.trans_le (hweak n cap flow S hcap), fun hclosed => h.trans (hsat n cap flow S hcap hclosed)⟩

end MaxflowMincutDualityDag.ReductionGate
