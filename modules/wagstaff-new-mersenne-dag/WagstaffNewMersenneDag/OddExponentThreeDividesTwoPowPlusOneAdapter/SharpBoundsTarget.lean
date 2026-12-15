import WagstaffNewMersenneDag.Specs

open scoped Classical

namespace WagstaffNewMersenneDag.OddExponentThreeDividesTwoPowPlusOneAdapter


theorem odd_exp_three_divides_wagstaff_ok : WagstaffNewMersenneDag.Specs.OddExponentThreeDividesTwoPowPlusOneAdapterSpec := by
  intro p hp
  have evenPower (k : ℕ) : (2^(2*k) : ℕ) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+2 by omega, Nat.pow_add, Nat.mul_mod, ih]
  have rem : (2^p+1) % 3 = 0 := by
    rw [show p = 2*(p/2)+1 by omega, Nat.pow_succ, Nat.add_mod, Nat.mul_mod, evenPower]
  have hd := Nat.dvd_of_mod_eq_zero rem
  exact ⟨hd, Nat.mul_div_cancel' hd⟩

end WagstaffNewMersenneDag.OddExponentThreeDividesTwoPowPlusOneAdapter
