import CarmichaelTotientDag.Specs

open scoped Classical

namespace CarmichaelTotientDag.OddIntegerDoublePartnerEliminator


theorem odd_double_partner_totient_ok : CarmichaelTotientDag.Specs.OddIntegerDoublePartnerEliminatorSpec := by
  intro n hn hodd
  have hc : Nat.Coprime 2 n := by
    exact (Nat.prime_two.coprime_iff_not_dvd).2 (by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega)
  refine ⟨2 * n, by omega, by omega, ?_⟩
  rw [Nat.totient_mul hc]
  simp

end CarmichaelTotientDag.OddIntegerDoublePartnerEliminator
