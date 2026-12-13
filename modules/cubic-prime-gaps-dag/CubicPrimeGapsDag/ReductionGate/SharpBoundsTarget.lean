import CubicPrimeGapsDag.Specs

namespace CubicPrimeGapsDag.ReductionGate
open CubicPrimeGapsDag.Specs

theorem reduction_gate_ok : ReductionGateSpec := by
  intro adapter first second tail n hn
  by_cases h₁ : n ≤ 500
  · exact first n hn h₁
  by_cases h₂ : n ≤ 1000
  · exact second n (by omega) h₂
  · exact (adapter n hn).mp (tail n (by omega))

#print axioms reduction_gate_ok
end CubicPrimeGapsDag.ReductionGate
