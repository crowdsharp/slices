import CarmichaelTotientDag.Specs

open scoped Classical

namespace CarmichaelTotientDag.TwoModFourHalfPartnerEliminator


theorem two_mod_four_partner_totient_ok : CarmichaelTotientDag.Specs.TwoModFourHalfPartnerEliminatorSpec := by
  intro n hn hmod
  have hsplit : n = 2 * (n / 2) := by omega
  have hodd : (n / 2) % 2 = 1 := by omega
  have hc : Nat.Coprime 2 (n / 2) := (Nat.prime_two.coprime_iff_not_dvd).2 (by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega)
  refine ⟨n / 2, by omega, by omega, ?_⟩
  conv_rhs => rw [hsplit]
  rw [Nat.totient_mul hc]
  simp

end CarmichaelTotientDag.TwoModFourHalfPartnerEliminator
