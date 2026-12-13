import W11CauchySecularRootR5Dag.Specs

open scoped Classical

namespace W11CauchySecularRootR5Dag.ReductionGate


theorem reduction_gate_ok : W11CauchySecularRootR5Dag.Specs.ReductionGateSpec := by
  intro htriangle hfactor hcap c₁ c₀ x hc₁ hc₀ hx
  exact hcap |x| (abs_nonneg x) (hfactor |x| (htriangle c₁ c₀ x hc₁ hc₀ hx))

end W11CauchySecularRootR5Dag.ReductionGate
