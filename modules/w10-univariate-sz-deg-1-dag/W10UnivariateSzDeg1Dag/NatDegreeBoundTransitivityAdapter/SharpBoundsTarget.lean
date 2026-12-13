import W10UnivariateSzDeg1Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg1Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg1Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg1Dag.NatDegreeBoundTransitivityAdapter
