import DiscreteCheegerDag.Specs

open scoped Classical

namespace DiscreteCheegerDag.ReductionGate


theorem reduction_gate_ok : DiscreteCheegerDag.Specs.ReductionGateSpec := by
  intro easy truncation sweep n d adj f μ hN hD hμ hlo hsym hreg hRay hmean hne heig
  refine ⟨easy n adj μ hN hμ hsym hRay, ?_⟩
  obtain ⟨g, hg, h₁, h₂, henergy⟩ := truncation n d adj f μ hN hD hμ hlo hsym hreg hmean hne heig
  exact sweep n d adj g μ hN hD hμ hlo hsym hreg hg h₁ h₂ henergy

end DiscreteCheegerDag.ReductionGate
