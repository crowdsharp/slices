import KellyPortfolioKktDag.Specs

open scoped Classical

namespace KellyPortfolioKktDag.ReductionGate


theorem reduction_gate_ok : KellyPortfolioKktDag.Specs.ReductionGateSpec := by
  intro sufficient necessary S d p R w hS hd hp hm hR hw hw1
  exact ⟨necessary S d p R w hS hd hp hm hR hw hw1,
    sufficient S d p R w hS hd hp hm hR hw hw1⟩

end KellyPortfolioKktDag.ReductionGate
