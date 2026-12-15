import W10UnivariateSzDeg10Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg10Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg10Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg10Dag.NatDegreeBoundTransitivityAdapter
