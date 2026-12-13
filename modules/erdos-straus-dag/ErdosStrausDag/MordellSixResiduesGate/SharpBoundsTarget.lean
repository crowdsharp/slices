import ErdosStrausDag.Specs

open ErdosStrausDag.Specs

namespace ErdosStrausDag.MordellSixResiduesGate

theorem mordell_six_residues_gate_ok : MordellSixResiduesGateSpec := by
  intro reduce easy first second hard
  apply reduce.2
  intro p hp
  by_cases h₁ : p ≤ 5000
  · exact first p hp.two_le h₁
  by_cases h₂ : p ≤ 10000
  · exact second p (by omega) h₂
  by_cases hclass : isMordellHardResidue840 p
  · exact hard p hp (by omega) hclass
  · exact easy p hp hclass

#print axioms mordell_six_residues_gate_ok

end ErdosStrausDag.MordellSixResiduesGate
