import RepunitPrimesDag.Specs

open scoped Classical

namespace RepunitPrimesDag.Beyond19PrimeExponentRepunitGate


theorem beyond19_repunit_gate_ok : RepunitPrimesDag.Specs.Beyond19PrimeExponentRepunitGateSpec := by
  intro h19 htail N
  by_cases hN : N ≤ 19
  · exact ⟨19, hN, h19.2⟩
  · obtain ⟨p, hp, _, hr⟩ := htail N (by omega)
    exact ⟨p, hp, hr⟩

end RepunitPrimesDag.Beyond19PrimeExponentRepunitGate
