import PrimorialPrimesDag.Specs

open scoped Classical

namespace PrimorialPrimesDag.Beyond31PrimorialPrimesGate


theorem beyond31_primorial_gate_ok : PrimorialPrimesDag.Specs.Beyond31PrimorialPrimesGateSpec := by
  intro h31 hlarge B
  by_cases h : B ≤ 31
  · exact ⟨31, h, h31.1, h31.2⟩
  · exact hlarge B (by omega)

end PrimorialPrimesDag.Beyond31PrimorialPrimesGate
