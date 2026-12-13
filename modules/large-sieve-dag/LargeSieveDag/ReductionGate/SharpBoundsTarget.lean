import LargeSieveDag.Specs

namespace LargeSieveDag.ReductionGate
open LargeSieveDag.Specs

theorem reduction_gate_ok : ReductionGateSpec := by
  intro dual majorant exchange N R a α δ hN hδ hδ₂ separated
  obtain ⟨w, hsum, hw, hmajor, htotal, hzero⟩ := majorant N δ hN hδ hδ₂
  exact dual N R α _ hN (add_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hδ.le))
    (exchange N R α δ w hN separated hsum hw hmajor htotal hzero) a

#print axioms reduction_gate_ok
end LargeSieveDag.ReductionGate
