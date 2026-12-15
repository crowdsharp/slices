import W8LandauN2p1Dag.Specs

open scoped Classical

namespace W8LandauN2p1Dag.OddBaseAboveOneCompositeLandauEliminator

open W8LandauN2p1Dag.Specs

theorem odd_ge3_n2p1_composite_ok : W8LandauN2p1Dag.Specs.OddBaseAboveOneCompositeLandauEliminatorSpec := by
  intro n hn hodd hp
  have hd : 2 ∣ n ^ 2 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two, Nat.mul_mod, hodd]
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · have hh : 9 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    omega

end W8LandauN2p1Dag.OddBaseAboveOneCompositeLandauEliminator
