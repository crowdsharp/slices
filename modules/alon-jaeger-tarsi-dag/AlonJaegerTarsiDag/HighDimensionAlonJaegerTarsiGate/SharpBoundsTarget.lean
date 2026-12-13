import AlonJaegerTarsiDag.Specs

open scoped Classical

namespace AlonJaegerTarsiDag.HighDimensionAlonJaegerTarsiGate


theorem high_dim_ajt_gate_ok : AlonJaegerTarsiDag.Specs.HighDimensionAlonJaegerTarsiGateSpec := by
  intro hsmall _ _ hlarge p n _ M hp hn hM
  by_cases h : n + 2 ≤ p
  · exact hsmall p n M hp hn h hM
  · exact hlarge p n M hp (by omega) hM

end AlonJaegerTarsiDag.HighDimensionAlonJaegerTarsiGate
