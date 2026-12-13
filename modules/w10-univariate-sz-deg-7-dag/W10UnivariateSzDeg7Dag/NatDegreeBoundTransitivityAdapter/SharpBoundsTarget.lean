import W10UnivariateSzDeg7Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg7Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg7Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

#print axioms natdeg_trans_ok

end W10UnivariateSzDeg7Dag.NatDegreeBoundTransitivityAdapter
