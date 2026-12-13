import ConwayThrackleDag.Specs

open scoped Classical

namespace ConwayThrackleDag.OrderFivePlusConwayThrackleGate


theorem n5_plus_conway_thrackle_gate_ok : ConwayThrackleDag.Specs.OrderFivePlusConwayThrackleGateSpec := by
  intro three four large n m u v pts γ hn hp huv hedges harcs hcross
  by_cases h₃ : n = 3
  · subst n
    exact three m u v huv hedges
  by_cases h₄ : n = 4
  · subst n
    exact four m u v pts γ hp huv hedges harcs hcross
  · exact large n m u v pts γ (by omega) hp huv hedges harcs hcross

end ConwayThrackleDag.OrderFivePlusConwayThrackleGate
