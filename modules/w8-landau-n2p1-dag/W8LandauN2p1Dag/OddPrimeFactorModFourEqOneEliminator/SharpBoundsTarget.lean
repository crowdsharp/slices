import W8LandauN2p1Dag.Specs
import Mathlib.NumberTheory.LegendreSymbol.Basic

open scoped Classical

namespace W8LandauN2p1Dag.OddPrimeFactorModFourEqOneEliminator


theorem odd_prime_div_n2p1_mod4_1_ok : W8LandauN2p1Dag.Specs.OddPrimeFactorModFourEqOneEliminatorSpec := by
  intro n p hp hge hdvd
  let : Fact p.Prime := ⟨hp⟩
  have hzero : (↑(n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have hsum : (n : ZMod p) ^ 2 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hzero
  have hsquare : (n : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hsum
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsquare
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

end W8LandauN2p1Dag.OddPrimeFactorModFourEqOneEliminator
