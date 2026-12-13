import W11ProphetCapH9Dag.Specs

open scoped Classical

namespace W11ProphetCapH9Dag.EqualityToInequalityProphetAdapter


theorem eq_to_le_prophet_ok : W11ProphetCapH9Dag.Specs.EqualityToInequalityProphetAdapterSpec := by
  intro L R h
  exact le_of_eq h

end W11ProphetCapH9Dag.EqualityToInequalityProphetAdapter
