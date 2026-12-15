import W11RennieCauchy1x11Dag.Specs

namespace W11RennieCauchy1x11Dag.UnitWeightCeilingNormalizationAdapter

theorem unit_weight_norm_ok : W11RennieCauchy1x11Dag.Specs.UnitWeightCeilingNormalizationAdapterSpec := by
  intro S W hW hS
  simpa only [hW, mul_one] using hS

#print axioms unit_weight_norm_ok

end W11RennieCauchy1x11Dag.UnitWeightCeilingNormalizationAdapter
