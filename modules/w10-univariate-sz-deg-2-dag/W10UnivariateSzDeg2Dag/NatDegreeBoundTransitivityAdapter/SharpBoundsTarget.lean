import W10UnivariateSzDeg2Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg2Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg2Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg2Dag.NatDegreeBoundTransitivityAdapter
