import KurepaLeftFactorialDag.Specs

namespace KurepaLeftFactorialDag.BeyondTwoThousandKurepaGate

open Specs

theorem beyond_2000_kurepa_gate_ok : BeyondTwoThousandKurepaGateSpec := by
  intro _ h1 h2 ht p hp hp2
  change ¬ p ∣ leftFact p
  by_cases hp1 : p ≤ 1000
  · exact h1 p hp hp2 hp1
  by_cases hp2000 : p ≤ 2000
  · exact h2 p hp (by omega) hp2000
  exact ht p hp (by omega)

#print axioms beyond_2000_kurepa_gate_ok

end KurepaLeftFactorialDag.BeyondTwoThousandKurepaGate
