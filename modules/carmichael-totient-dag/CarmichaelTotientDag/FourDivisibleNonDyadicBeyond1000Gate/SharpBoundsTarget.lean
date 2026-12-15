import CarmichaelTotientDag.Specs

open scoped Classical

namespace CarmichaelTotientDag.FourDivisibleNonDyadicBeyond1000Gate


theorem four_div_non_dyadic_totient_gate_ok : CarmichaelTotientDag.Specs.FourDivisibleNonDyadicBeyond1000GateSpec := by
  intro odd half powers large n hn
  by_cases hp : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := hp
    exact powers.1 k
  · by_cases ht : n ≤ 1000
    · exact powers.2 n hn ht
    · by_cases ho : n % 2 = 1
      · exact odd n hn ho
      · by_cases hf : n % 4 = 2
        · exact half n (by omega) hf
        · exact large n (by omega) (by omega) hp

end CarmichaelTotientDag.FourDivisibleNonDyadicBeyond1000Gate
