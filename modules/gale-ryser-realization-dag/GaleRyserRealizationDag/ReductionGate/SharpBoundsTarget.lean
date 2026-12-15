import GaleRyserRealizationDag.Specs

open scoped Classical

namespace GaleRyserRealizationDag.ReductionGate


theorem reduction_gate_ok : GaleRyserRealizationDag.Specs.ReductionGateSpec := by
  intro forward backward m n r c hmono
  constructor
  · rintro ⟨M, h01, hrow, hcol⟩
    exact forward m n r c M h01 hrow hcol
  · rintro ⟨hmass, hprefix⟩
    exact backward m n r c hmono hmass hprefix

end GaleRyserRealizationDag.ReductionGate
