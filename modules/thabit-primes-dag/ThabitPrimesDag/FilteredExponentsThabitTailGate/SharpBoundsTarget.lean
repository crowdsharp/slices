import ThabitPrimesDag.Specs

open scoped Classical

namespace ThabitPrimesDag.FilteredExponentsThabitTailGate


theorem filtered_thabit_tail_gate_ok : ThabitPrimesDag.Specs.FilteredExponentsThabitTailGateSpec := by
  intro _ _ hprefix htail N
  by_cases hN : N ≤ 18
  · exact hprefix N hN
  · obtain ⟨n, hn, _, _, hp⟩ := htail N (by omega)
    exact ⟨n, hn, hp⟩

end ThabitPrimesDag.FilteredExponentsThabitTailGate
