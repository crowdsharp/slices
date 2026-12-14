import Hadamard4kMatricesDag.Specs

open scoped Classical

namespace Hadamard4kMatricesDag.OddMultiplierFivePlusHadamardGate

theorem odd_multiplier_hadamard_gate_ok : Specs.OddMultiplierFivePlusHadamardGateSpec := by
  intro hdouble _ hsmall hodd k
  change 1 ≤ k → Specs.HasHadamard4k k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hs : k ≤ 3
    · exact hsmall k hk hs
    by_cases ho : k % 2 = 1
    · exact hodd k (by omega) ho
    have he : k = 2 * (k / 2) := by omega
    exact he ▸ hdouble (k/2) (by omega) (ih (k/2) (by omega) (by omega))

end Hadamard4kMatricesDag.OddMultiplierFivePlusHadamardGate
