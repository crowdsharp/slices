import W11ProphetCapH5Dag.Specs

namespace W11ProphetCapH5Dag.EqualityToInequalityProphetAdapter

open Specs

theorem eq_to_le_prophet_ok : EqualityToInequalityProphetAdapterSpec :=
  fun _ _ h => h.le

#print axioms eq_to_le_prophet_ok

end W11ProphetCapH5Dag.EqualityToInequalityProphetAdapter
