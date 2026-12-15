import W10UnivariateSzDeg4Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg4Dag.NatCardToRealUpperCastAdapter


theorem nat_to_real_cast_ok : W10UnivariateSzDeg4Dag.Specs.NatCardToRealUpperCastAdapterSpec := by
  intro c h
  exact_mod_cast h

end W10UnivariateSzDeg4Dag.NatCardToRealUpperCastAdapter
