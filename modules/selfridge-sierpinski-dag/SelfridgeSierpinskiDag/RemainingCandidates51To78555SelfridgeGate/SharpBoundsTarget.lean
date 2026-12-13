import SelfridgeSierpinskiDag.Specs

open scoped Classical

namespace SelfridgeSierpinskiDag.RemainingCandidates51To78555SelfridgeGate


theorem k51_to_78555_selfridge_gate_ok : SelfridgeSierpinskiDag.Specs.RemainingCandidates51To78555SelfridgeGateSpec := by
  intro hcover hsmall hmid hlarge
  refine ⟨hcover, ?_⟩
  intro k hk hbound
  by_cases h19 : k ≤ 19
  · exact hsmall k hk h19
  · by_cases h49 : k ≤ 49
    · exact hmid k hk (by omega) h49
    · exact hlarge k hk (by omega) hbound

end SelfridgeSierpinskiDag.RemainingCandidates51To78555SelfridgeGate
