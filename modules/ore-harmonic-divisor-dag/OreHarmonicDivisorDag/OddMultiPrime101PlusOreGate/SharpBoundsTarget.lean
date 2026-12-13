import OreHarmonicDivisorDag.Specs

open scoped Classical

namespace OreHarmonicDivisorDag.OddMultiPrime101PlusOreGate


theorem odd_multiprime_101_ore_gate_ok : OreHarmonicDivisorDag.Specs.OddMultiPrime101PlusOreGateSpec := by
  intro hprime hsmall hlarge n hn hdiv
  by_cases hnsmall : n ≤ 99
  · exact hsmall n hn hnsmall hdiv
  · by_contra! heven
    have hodd : n % 2 = 1 := by omega
    have h101 : 101 ≤ n := by omega
    have hnpp : ∀ p a : ℕ, Nat.Prime p → 1 ≤ a → n ≠ p ^ a := by
      intro p a hp ha heq
      exact hprime p a hp ha (heq ▸ hdiv)
    exact hlarge n h101 hodd hnpp hdiv

end OreHarmonicDivisorDag.OddMultiPrime101PlusOreGate
