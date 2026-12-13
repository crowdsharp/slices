import AmicableNumbersDag.Specs

open scoped Classical

namespace AmicableNumbersDag.Beyond17296AmicableTailGate


theorem beyond_17296_amicable_gate_ok : AmicableNumbersDag.Specs.Beyond17296AmicableTailGateSpec := by
  intro _ _ hprefix htail N
  change ∃ m n : ℕ, N ≤ m ∧ Specs.IsAmicablePair m n
  by_cases h : N ≤ 17296
  · exact hprefix N h
  exact htail N (by omega)

end AmicableNumbersDag.Beyond17296AmicableTailGate
