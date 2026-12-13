import W9RoughgardenMu113Dag.Specs

open scoped Classical

namespace W9RoughgardenMu113Dag.ReductionGate


theorem reduction_gate_ok : W9RoughgardenMu113Dag.Specs.ReductionGateSpec := by
  intro hy hb hs m a b x y h
  exact hs m a b x y
    (fun e => hy (a e) (x e) (y e) (h e).1)
    (fun e => hb (b e) (x e) (y e) (h e).2.1 (h e).2.2.1 (h e).2.2.2)

end W9RoughgardenMu113Dag.ReductionGate
