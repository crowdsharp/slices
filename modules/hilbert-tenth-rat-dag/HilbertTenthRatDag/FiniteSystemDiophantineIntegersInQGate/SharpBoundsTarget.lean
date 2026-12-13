import HilbertTenthRatDag.Specs

open scoped Classical

namespace HilbertTenthRatDag.FiniteSystemDiophantineIntegersInQGate


theorem finite_sys_h10q_gate_ok : HilbertTenthRatDag.Specs.FiniteSystemDiophantineIntegersInQGateSpec := by
  intro _ hmerge _ hsys
  obtain ⟨m, r, F, _, _, hF⟩ := hsys
  obtain ⟨P, hP⟩ := hmerge m r F
  refine ⟨m, P, fun q => (hF q).trans ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (hP _).mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (hP _).mpr hy⟩

end HilbertTenthRatDag.FiniteSystemDiophantineIntegersInQGate
