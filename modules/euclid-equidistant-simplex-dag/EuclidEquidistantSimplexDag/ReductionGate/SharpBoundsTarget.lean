import EuclidEquidistantSimplexDag.Specs

open scoped Classical

namespace EuclidEquidistantSimplexDag.ReductionGate


theorem reduction_gate_ok : EuclidEquidistantSimplexDag.Specs.ReductionGateSpec := by
  intro gram independent dimension d m pts hm hd
  cases m with
  | zero => omega
  | succ r =>
    let u (i : Fin r) (k : Fin d) := pts i.succ k - pts 0 k
    exact Nat.succ_le_succ (dimension d r u (independent d r u (gram d r pts hd)))

end EuclidEquidistantSimplexDag.ReductionGate
