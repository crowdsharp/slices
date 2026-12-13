import W10UnivariateSzDeg9Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg9Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg9Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg9Dag.NatDegreeBoundTransitivityAdapter
