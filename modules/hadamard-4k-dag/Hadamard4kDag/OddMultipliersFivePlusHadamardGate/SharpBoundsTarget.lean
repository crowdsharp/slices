import Hadamard4kDag.Specs

open scoped Classical

namespace Hadamard4kDag.OddMultipliersFivePlusHadamardGate


theorem odd_k5_plus_hadamard_gate_ok : Hadamard4kDag.Specs.OddMultipliersFivePlusHadamardGateSpec := by

  intro double _power small frontier k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hsmall : k ≤ 3
    · exact small k hk hsmall
    by_cases hodd : k % 2 = 1
    · exact frontier k (by omega) hodd
    have hhalf : 1 ≤ k / 2 := by omega
    have hdim : 2 * (4 * (k / 2)) = 4 * k := by omega
    let P (n : ℕ) := ∃ M : Matrix (Fin n) (Fin n) ℤ, Specs.isHadamard M
    change P (4*k)
    rw [← hdim]
    exact double.2 (4 * (k/2)) (by omega) (ih (k/2) (by omega) hhalf)


end Hadamard4kDag.OddMultipliersFivePlusHadamardGate
