import W9RoughgardenMu14Dag.Specs

namespace W9RoughgardenMu14Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro quad linear aggregate n a b x y h
  refine aggregate n a b x y (fun i => quad _ _ _ (h i).1) ?_
  intro i
  obtain ⟨_, hb, hx, hy⟩ := h i
  exact linear _ _ _ hb hx hy

#print axioms reduction_gate_ok
end W9RoughgardenMu14Dag.ReductionGate
