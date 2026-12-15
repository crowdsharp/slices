import W10UnivariateSzDeg5Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg5Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg5Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

end W10UnivariateSzDeg5Dag.NatDegreeBoundTransitivityAdapter
