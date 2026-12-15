import W10UnivariateSzDeg9Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg9Dag.NatCardToRealUpperCastAdapter


theorem nat_to_real_cast_ok : W10UnivariateSzDeg9Dag.Specs.NatCardToRealUpperCastAdapterSpec := by
  intro c h
  exact_mod_cast h

end W10UnivariateSzDeg9Dag.NatCardToRealUpperCastAdapter
