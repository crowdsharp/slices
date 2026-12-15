import AgohGiugaPrimalityDag.Specs

namespace AgohGiugaPrimalityDag.OddComposite37PlusAgohGiugaGate

open Specs

theorem odd36_plus_agoh_giuga_gate_ok : OddComposite37PlusAgohGiugaGateSpec := by
  intro hprime heven hsmall hlarge n hn
  refine ⟨?_, hprime n⟩
  intro hsum
  by_cases h : n ≤ 35
  · exact (hsmall n hn h).mp hsum
  · by_cases he : 2 ∣ n
    · exact (heven n (by omega) he hsum).elim
    · exact hlarge n (by omega) (by omega) hsum

#print axioms odd36_plus_agoh_giuga_gate_ok

end AgohGiugaPrimalityDag.OddComposite37PlusAgohGiugaGate
