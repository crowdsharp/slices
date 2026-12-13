import W10UnivariateSzDeg8Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg8Dag.NatDegreeBoundTransitivityAdapter


theorem natdeg_trans_ok : W10UnivariateSzDeg8Dag.Specs.NatDegreeBoundTransitivityAdapterSpec := by
  intro c deg hc hd
  exact hc.trans hd

#print axioms natdeg_trans_ok

end W10UnivariateSzDeg8Dag.NatDegreeBoundTransitivityAdapter
