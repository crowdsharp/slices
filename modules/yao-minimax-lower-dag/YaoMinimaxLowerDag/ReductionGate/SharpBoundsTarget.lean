import YaoMinimaxLowerDag.Specs

open scoped Classical

namespace YaoMinimaxLowerDag.ReductionGate


theorem reduction_gate_ok : YaoMinimaxLowerDag.Specs.ReductionGateSpec := by
  intro swap minimum maximum A X cost p μ hA hX hp hp1 hμ hμ1
  obtain ⟨a, ha⟩ := minimum A p (fun a => ∑ x : Fin X, μ x * cost a x) hA hp hp1
  obtain ⟨x, hx⟩ := maximum X μ (fun x => ∑ a : Fin A, p a * cost a x) hX hμ hμ1
  exact ⟨a, x, ha.trans ((swap A X cost p μ).le.trans hx)⟩

end YaoMinimaxLowerDag.ReductionGate
