import GilbertVarshamovDag.Specs

namespace GilbertVarshamovDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  classical
  intro size cover union q n d hq hn hd hdn
  obtain ⟨C, hC, hcover⟩ := cover q n d hq hn hd hdn
  let B (x : Fin n → Fin q) := Finset.univ.filter fun y : Fin n → Fin q =>
    (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card < d
  refine ⟨C, hC, union q n _ C B (fun x _ => (size q n d x hq hn hd hdn).le) ?_⟩
  intro y
  obtain ⟨x, hx, hy⟩ := hcover y
  exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

#print axioms reduction_gate_ok
end GilbertVarshamovDag.ReductionGate
