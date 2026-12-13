import W12WardropPoaBeta10Dag.Specs

open scoped Classical

namespace W12WardropPoaBeta10Dag.ReductionGate


theorem reduction_gate_ok : W12WardropPoaBeta10Dag.Specs.ReductionGateSpec := by
  intro hpoint hsum hdiv n a b x y hcal hvari
  apply hdiv _ _ (hsum n a b x y ?_ hvari)
  intro e
  obtain ⟨ha, hb, hx, hy, he⟩ := hcal e
  exact hpoint (a e) (b e) (x e) (y e) ha hb hx hy he

end W12WardropPoaBeta10Dag.ReductionGate
