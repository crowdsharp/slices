import AlonTarsiLatinDag.Specs

open scoped Classical

namespace AlonTarsiLatinDag.OrderFourPlusAlonTarsiGate


theorem order_four_plus_alon_tarsi_gate_ok : AlonTarsiLatinDag.Specs.OrderFourPlusAlonTarsiGateSpec := by
  intro h₂ _ htail m hm
  change Specs.alonTarsiSum (2 * m) ≠ 0
  by_cases h : m = 1
  · subst m
    exact h₂.2
  exact htail m (by omega)

end AlonTarsiLatinDag.OrderFourPlusAlonTarsiGate
