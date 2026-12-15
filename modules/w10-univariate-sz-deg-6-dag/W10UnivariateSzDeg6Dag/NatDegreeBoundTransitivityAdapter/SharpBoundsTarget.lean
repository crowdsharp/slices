import W10UnivariateSzDeg6Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg6Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg6Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg6Dag.NatDegreeBoundTransitivityAdapter
