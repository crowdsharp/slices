import BermondThomassenDicycDag.Specs

namespace BermondThomassenDicycDag.FourPlusCyclesBermondThomassenGate

theorem k4_plus_bermond_thomassen_gate_ok : Specs.FourPlusCyclesBermondThomassenGateSpec := by
  intro one two three large n k D hn hk hloop hdeg
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | h
  · exact one n D hn hloop (fun u => by simpa using hdeg u)
  · exact two n D hn hloop (fun u => by simpa using hdeg u)
  · exact three n D hn hloop (fun u => by simpa using hdeg u)
  · exact large n k D hn h hloop hdeg

#print axioms k4_plus_bermond_thomassen_gate_ok
end BermondThomassenDicycDag.FourPlusCyclesBermondThomassenGate
