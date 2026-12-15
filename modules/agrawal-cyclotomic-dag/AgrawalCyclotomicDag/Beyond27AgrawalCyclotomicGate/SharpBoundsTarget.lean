import AgrawalCyclotomicDag.Specs

open scoped Classical

namespace AgrawalCyclotomicDag.Beyond27AgrawalCyclotomicGate


theorem n29_plus_agrawal_gate_ok : AgrawalCyclotomicDag.Specs.Beyond27AgrawalCyclotomicGateSpec := by
  intro hsmall hmid hlarge n r hn hodd h2 hr hcop hdiv hcong
  by_cases h17 : n ≤ 17
  · exact hsmall n r hn h17 hodd h2 hr hcop hdiv hcong
  · by_cases h27 : n ≤ 27
    · exact hmid n r (by omega) h27 hodd h2 hr hcop hdiv hcong
    · exact hlarge n r (by omega) hodd h2 hr hcop hdiv hcong

end AgrawalCyclotomicDag.Beyond27AgrawalCyclotomicGate
