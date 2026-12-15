import TwinPrimesDag.Specs

namespace TwinPrimesDag.Mod6TailTwinPrimeGate

theorem mod6_tail_twin_gate_ok : TwinPrimesDag.Specs.Mod6TailTwinPrimeGateSpec := by
  intro _ _ initial tail N
  rcases le_or_gt N 100000 with h | h
  · exact initial N h
  · obtain ⟨k, hk, ht⟩ := tail N h
    exact ⟨6 * k - 1, hk, ht⟩

end TwinPrimesDag.Mod6TailTwinPrimeGate
