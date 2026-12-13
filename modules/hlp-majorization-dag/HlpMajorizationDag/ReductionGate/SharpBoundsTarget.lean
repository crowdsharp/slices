import HlpMajorizationDag.Specs

open scoped Classical

namespace HlpMajorizationDag.ReductionGate


theorem reduction_gate_ok : HlpMajorizationDag.Specs.ReductionGateSpec := by
  intro forward reverse n x y hmono
  constructor
  · rintro ⟨hsum, hprefix⟩
    exact reverse n x y hmono hsum hprefix
  · rintro ⟨M, hnonneg, hrow, hcol, hmul⟩
    exact forward n x y M hmono hnonneg hrow hcol hmul

end HlpMajorizationDag.ReductionGate
