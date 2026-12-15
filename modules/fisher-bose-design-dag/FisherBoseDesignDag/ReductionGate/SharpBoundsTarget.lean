import FisherBoseDesignDag.Specs

open scoped Classical

namespace FisherBoseDesignDag.ReductionGate


theorem reduction_gate_ok : FisherBoseDesignDag.Specs.ReductionGateSpec := by
  intro _ independent rank v b lam M _ hlam hbin hrows hprod
  exact rank v b (fun i j => (M i j : ℝ)) (independent v b lam M hlam hbin hrows hprod)

end FisherBoseDesignDag.ReductionGate
