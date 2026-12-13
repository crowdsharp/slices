import W11ProphetCapH6Dag.Specs

open scoped Classical

namespace W11ProphetCapH6Dag.EqualityToInequalityProphetAdapter


theorem eq_to_le_prophet_ok : W11ProphetCapH6Dag.Specs.EqualityToInequalityProphetAdapterSpec := by
  intro L R h
  exact le_of_eq h

end W11ProphetCapH6Dag.EqualityToInequalityProphetAdapter
