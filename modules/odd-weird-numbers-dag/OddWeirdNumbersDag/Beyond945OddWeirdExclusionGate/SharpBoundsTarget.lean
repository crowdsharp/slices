import OddWeirdNumbersDag.Specs

open scoped Classical

namespace OddWeirdNumbersDag.Beyond945OddWeirdExclusionGate


theorem beyond945_odd_weird_gate_ok : OddWeirdNumbersDag.Specs.Beyond945OddWeirdExclusionGateSpec := by
  intro _ hprime hsmall hlarge
  rintro ⟨n, hodd, hweird⟩
  by_cases h : n ≤ 945
  · exact hsmall n h hodd hweird
  · apply hlarge n (by omega) hodd _ hweird
    rintro ⟨p, k, hp, rfl⟩
    exact hprime p k hp hweird

end OddWeirdNumbersDag.Beyond945OddWeirdExclusionGate
