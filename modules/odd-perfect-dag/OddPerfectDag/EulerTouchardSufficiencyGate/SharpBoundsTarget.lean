import OddPerfectDag.Specs

open OddPerfectDag.Specs

namespace OddPerfectDag.EulerTouchardSufficiencyGate

theorem euler_touchard_gate_ok : EulerTouchardSufficiencyGateSpec := by
  intro euler touchard small large N hN hOdd hsum
  have hPerfect : IsOddPerfect N := ⟨hN, hOdd, hsum⟩
  rcases le_or_gt N 10000 with h | h
  · exact small N hN h hPerfect
  · exact large N h (euler N hPerfect) (touchard N hPerfect) hPerfect

#print axioms euler_touchard_gate_ok

end OddPerfectDag.EulerTouchardSufficiencyGate
