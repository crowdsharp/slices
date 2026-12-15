import W10UnivariateSzDeg5Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg5Dag.NatCardToRealUpperCastAdapter


theorem nat_to_real_cast_ok : W10UnivariateSzDeg5Dag.Specs.NatCardToRealUpperCastAdapterSpec := by
  intro c h
  exact_mod_cast h

end W10UnivariateSzDeg5Dag.NatCardToRealUpperCastAdapter
