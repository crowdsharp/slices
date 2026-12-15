import ExpanderMixingDag.Specs
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ExpanderMixingDag.ReductionGate


theorem reduction_gate_ok : ExpanderMixingDag.Specs.ReductionGateSpec := by
  intro edge centered polar n d lam adj hn hlam hsym hreg hquad S T
  obtain ⟨hS, hSsq, hform⟩ := centered n d adj S T hn hsym hreg
  obtain ⟨hT, hTsq, _⟩ := centered n d adj T S hn hsym hreg
  have h := polar n lam adj hlam hsym hquad (Specs.centeredInd n S) (Specs.centeredInd n T) hS hT
  rw [hform, hSsq, hTsq] at h
  rw [edge n adj S T]
  convert h using 1
  ring

end ExpanderMixingDag.ReductionGate
