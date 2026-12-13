import HarborthIntegerPlanarDag.Specs

namespace HarborthIntegerPlanarDag.FivePlusRationalEdgeHarborthGate

open HarborthIntegerPlanarDag.Specs

theorem n5_rational_harborth_gate_ok : FivePlusRationalEdgeHarborthGateSpec := by
  intro scale _ small large n adj hdiag hsymm hex
  by_cases hn : n ≤ 4
  · exact small n adj hn hdiag hsymm hex
  · exact scale n adj (large n adj (by omega) hdiag hsymm hex)

#print axioms n5_rational_harborth_gate_ok

end HarborthIntegerPlanarDag.FivePlusRationalEdgeHarborthGate
