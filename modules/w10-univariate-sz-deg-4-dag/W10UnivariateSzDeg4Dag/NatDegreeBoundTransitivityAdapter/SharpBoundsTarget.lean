import W10UnivariateSzDeg4Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg4Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg4Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg4Dag.NatDegreeBoundTransitivityAdapter
